module

public import DifferentialGeometry.Analysis.Integration.Measure.Boundary
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison
public import DifferentialGeometry.Geometry.Measure.CuspAngleDensity
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFinitePatch
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspProductUpperDistance
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryGeometry
public import DifferentialGeometry.Topology.Manifold.HalfLine

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Function
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal Real

namespace DifferentialGeometry.Geometry.Collapse

local notation "E₂" => EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

local instance BoundaryScale.instMeasE₂ : MeasurableSpace E₂ := borel E₂
private local instance instBorelE₂ : BorelSpace E₂ := ⟨rfl⟩
local instance BoundaryScale.instMeasE₃ : MeasurableSpace E₃ := borel E₃
private local instance instBorelE₃ : BorelSpace E₃ := ⟨rfl⟩
local instance instMeasTorus : MeasurableSpace Topology.Torus := borel Topology.Torus
private local instance instBorelTorus : BorelSpace Topology.Torus := ⟨rfl⟩

def cuspAngleSet (S : Set (Topology.Torus × ℝ)) : Set E₃ :=
  {v | (cuspCoordEquiv v).1 ∈ Measure.torusAngleDomain ∧
    (Measure.torusAngleParam (cuspCoordEquiv v).1, v 2) ∈ S}

theorem measurableSet_prod_of_borel {S : Set (Topology.Torus × ℝ)}
    (hS : MeasurableSet[borel (Topology.Torus × ℝ)] S) : MeasurableSet S := by
  rwa [BorelSpace.measurable_eq (α := Topology.Torus × ℝ)]

theorem measurable_prodMap_torusAngleParam :
    Measurable (Prod.map Measure.torusAngleParam id : E₂ × ℝ → Topology.Torus × ℝ) :=
  Measure.measurable_torusAngleParam.prodMap measurable_id

theorem cuspAngleSet_eq_preimage (S : Set (Topology.Torus × ℝ)) :
    cuspAngleSet S = cuspCoordEquiv ⁻¹'
      (Prod.map Measure.torusAngleParam id ⁻¹' S ∩ Measure.torusAngleDomain ×ˢ univ) := by
  ext v
  simp only [cuspAngleSet, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true,
    cuspCoordEquiv_apply_snd]
  exact and_comm

theorem measurableSet_cuspAngleSet {S : Set (Topology.Torus × ℝ)}
    (hS : MeasurableSet[borel (Topology.Torus × ℝ)] S) : MeasurableSet (cuspAngleSet S) := by
  rw [cuspAngleSet_eq_preimage]
  exact cuspCoordEquiv.continuous.measurable
    ((measurable_prodMap_torusAngleParam (measurableSet_prod_of_borel hS)).inter
      (Measure.measurableSet_torusAngleDomain.prod MeasurableSet.univ))

theorem preimage_cuspAngleSet (S : Set (Topology.Torus × ℝ)) :
    cuspCoordEquiv.symm ⁻¹' cuspAngleSet S =
      Prod.map Measure.torusAngleParam id ⁻¹' S ∩ Measure.torusAngleDomain ×ˢ univ := by
  rw [cuspAngleSet_eq_preimage, ← preimage_comp]
  simp

theorem setLIntegral_cuspAngleSet_eq (gT : SmoothRiemannianMetric torusModel Topology.Torus)
    {S : Set (Topology.Torus × ℝ)} (hS : MeasurableSet[borel (Topology.Torus × ℝ)] S) :
    ∫⁻ v in cuspAngleSet S, ENNReal.ofReal (cuspAngleConstant * (Real.exp (-v 2) *
        Analysis.Integration.Measure.Parametric.paramDensity gT Measure.torusAngleParam (cuspCoordEquiv v).1)) ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E₃)) =
      ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT)
        volume).withDensity fun p => ENNReal.ofReal (Real.exp (-p.2))) S := by
  set ρ : E₂ → ℝ := Analysis.Integration.Measure.Parametric.paramDensity gT Measure.torusAngleParam with hρ
  have hρc : Continuous ρ := Measure.continuous_paramDensity_torusAngleParam gT
  set F : E₂ × ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (-w.2) * ρ w.1) with hF
  have hFm : Measurable F :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp continuous_snd.neg).mul (hρc.comp continuous_fst)).measurable
  have hS' := measurableSet_prod_of_borel hS
  have hK := measurableSet_cuspAngleSet hS
  have hL : ∫⁻ v in cuspAngleSet S, ENNReal.ofReal (cuspAngleConstant * (Real.exp (-v 2) *
      ρ (cuspCoordEquiv v).1)) ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E₃)) =
      ∫⁻ w in Prod.map Measure.torusAngleParam id ⁻¹' S ∩ Measure.torusAngleDomain ×ˢ univ, F w
        ∂((Analysis.Integration.Measure.Chart.modelHaar (E := E₂)).prod volume) := by
    rw [← preimage_cuspAngleSet, ← setLIntegral_smul_modelHaar_eq hK hFm, Measure.restrict_smul,
      lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    rw [ENNReal.ofReal_mul cuspAngleConstant_nonneg]
    rfl
  have hμ0 : @Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT)
      volume = Measure.map (Prod.map Measure.torusAngleParam id)
        ((((Analysis.Integration.Measure.Chart.modelHaar (E := E₂)).restrict Measure.torusAngleDomain).withDensity
          fun u => ENNReal.ofReal (ρ u)).prod volume) := by
    rw [Measure.riemannianVolumeMeasure_torus_eq_map gT, ← Measure.map_prod_map _ _ Measure.measurable_torusAngleParam
      measurable_id, Measure.map_id (μ := (volume : Measure ℝ))]
  have hρm : Measurable fun u => ENNReal.ofReal (ρ u) :=
    ENNReal.measurable_ofReal.comp hρc.measurable
  have hρm1 : Measurable fun w : E₂ × ℝ => ENNReal.ofReal (ρ w.1) :=
    ENNReal.measurable_ofReal.comp (hρc.comp continuous_fst).measurable
  have hexpm : Measurable fun p : Topology.Torus × ℝ => ENNReal.ofReal (Real.exp (-p.2)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_snd.neg).measurable
  have hexpm' : Measurable fun w : E₂ × ℝ => ENNReal.ofReal (Real.exp (-w.2)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_snd.neg).measurable
  have hν : (((Analysis.Integration.Measure.Chart.modelHaar (E := E₂)).restrict Measure.torusAngleDomain).withDensity
      fun u => ENNReal.ofReal (ρ u)).prod (volume : Measure ℝ) =
      (((Analysis.Integration.Measure.Chart.modelHaar (E := E₂)).prod volume).restrict (Measure.torusAngleDomain ×ˢ univ)).withDensity
        fun w => ENNReal.ofReal (ρ w.1) := by
    rw [prod_withDensity_left hρm, Measure.restrict_prod_eq_prod_univ]
  have hpre := measurable_prodMap_torusAngleParam hS'
  rw [hL, withDensity_apply _ hS', hμ0, setLIntegral_map hS' hexpm
    measurable_prodMap_torusAngleParam, hν, setLIntegral_withDensity_eq_setLIntegral_mul _
      (g := fun x => ENNReal.ofReal (Real.exp (-(Prod.map Measure.torusAngleParam id x).2))) hρm1 hexpm' hpre, Measure.restrict_restrict hpre]
  refine lintegral_congr fun w => ?_
  simp only [hF, Pi.mul_apply]
  change ENNReal.ofReal (Real.exp (-w.2) * ρ w.1) =
    ENNReal.ofReal (ρ w.1) * ENNReal.ofReal (Real.exp (-w.2))
  rw [mul_comm]
  exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)

universe u

theorem image_lift_eq_image_cuspAngleSet (S : Set (Topology.Torus × ℝ)) :
    (fun p : Topology.Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S = cuspAngleParam '' cuspAngleSet S := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨u, hu, hut⟩ := Measure.exists_mem_torusAngleDomain_eq p.1
    refine ⟨cuspCoordEquiv.symm (u, p.2), ?_, ?_⟩
    · change (cuspCoordEquiv (cuspCoordEquiv.symm (u, p.2))).1 ∈ Measure.torusAngleDomain ∧
        (Measure.torusAngleParam (cuspCoordEquiv (cuspCoordEquiv.symm (u, p.2))).1,
          (cuspCoordEquiv (cuspCoordEquiv.symm (u, p.2))).2) ∈ S
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hu, by rw [hut]; exact hp⟩
    · change (Measure.torusAngleParam (cuspCoordEquiv (cuspCoordEquiv.symm (u, p.2))).1,
        halfSpaceOneLift (cuspCoordEquiv (cuspCoordEquiv.symm (u, p.2))).2) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, hut]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(Measure.torusAngleParam (cuspCoordEquiv v).1, v 2), hv.2, rfl⟩

theorem injOn_cuspAngleParam :
    InjOn cuspAngleParam {v : E₃ | (cuspCoordEquiv v).1 ∈ Measure.torusAngleDomain ∧ 0 ≤ v 2} := by
  intro v hv v' hv' h
  simp only [cuspAngleParam, Prod.mk.injEq] at h
  have h1 := Measure.injOn_torusAngleParam hv.1 hv'.1 h.1
  have h2 := halfSpaceOneLift_injOn_Ici hv.2 hv'.2 h.2
  apply cuspCoordEquiv.injective
  exact Prod.ext h1 h2

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.volume_transfer_of_pos (e : CuspEmbedding W g K δ X) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1) {S : Set (Topology.Torus × ℝ)} (hS : MeasurableSet[borel (Topology.Torus × ℝ)] S)
    (hSd : ∀ p ∈ S, 0 < p.2 ∧ p.2 < cuspDepth) :
    ENNReal.ofReal ((1 - δ) ^ ((3 : ℝ) / 2)) *
        ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
          (riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric) volume).withDensity
            fun p => ENNReal.ofReal (Real.exp (-p.2))) S ≤
        riemannianVolumeMeasure W.model W.Carrier g
          (e.toFun '' ((fun p : Topology.Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S)) ∧
      riemannianVolumeMeasure W.model W.Carrier g
          (e.toFun '' ((fun p : Topology.Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S)) ≤
        ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) *
        ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
          (riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric) volume).withDensity
            fun p => ENNReal.ofReal (Real.exp (-p.2))) S := by
  set gT := e.cusp.torusMetric
  set KS := cuspAngleSet S with hKSdef
  set U : Set E₃ := {v | 0 < v 2 ∧ v 2 < cuspDepth} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun v : E₃ => v 2)).inter
      (isOpen_lt (by fun_prop : Continuous fun v : E₃ => v 2) continuous_const)
  have hKU : KS ⊆ U := fun v hv => hSd _ hv.2
  have hKm : MeasurableSet KS := measurableSet_cuspAngleSet hS
  have hΨ : ContMDiffOn 𝓘(ℝ, E₃) W.model 1 (e.toFun ∘ cuspAngleParam) U :=
    (e.contMDiffOn.of_le (by exact_mod_cast Nat.le_add_left 1 K)).comp
      ((contMDiffOn_cuspAngleParam.mono fun v hv => by exact hv.1.le).of_le (by exact_mod_cast le_top))
      fun v hv => cuspAngleParam_mem_cuspDomain hv.2
  have hinj : InjOn (e.toFun ∘ cuspAngleParam) KS := by
    intro v hv v' hv' h
    have hvU := hKU hv
    have hv'U := hKU hv'
    have h1 : cuspAngleParam v = cuspAngleParam v' :=
      congrArg Subtype.val (e.isEmbedding.injective
        (a₁ := ⟨_, cuspAngleParam_mem_cuspDomain hvU.2⟩)
        (a₂ := ⟨_, cuspAngleParam_mem_cuspDomain hv'U.2⟩) h)
    exact injOn_cuspAngleParam ⟨hv.1, hvU.1.le⟩ ⟨hv'.1, hv'U.1.le⟩ h1
  have hT : e.toFun '' ((fun p : Topology.Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S) =
      (e.toFun ∘ cuspAngleParam) '' KS := by
    rw [image_lift_eq_image_cuspAngleSet, image_comp]
  have hvol := Analysis.Integration.Measure.Parametric.riemannianVolumeMeasure_image_eq g hUo hKm hKU hΨ hinj
  have hμ := setLIntegral_cuspAngleSet_eq gT hS
  rw [hT, hvol, ← hμ]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hKm fun v hv => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hδ.le) _)]
    exact ENNReal.ofReal_le_ofReal (e.paramDensity_cuspAngle_bounds hδ0 hδ (hKU hv).1 (hKU hv).2).1
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hKm fun v hv => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    exact ENNReal.ofReal_le_ofReal (e.paramDensity_cuspAngle_bounds hδ0 hδ (hKU hv).1 (hKU hv).2).2

theorem riemannianVolumeMeasure_boundary_carrierModel_eq_zero (k : CarrierModel) {M : Type*}
    [TopologicalSpace M] [ChartedSpace k.Space M] [IsManifold k.model ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric k.model M) :
    riemannianVolumeMeasure k.model M g (k.model.boundary M) = 0 := by
  cases k with
  | closed =>
    have h : (CarrierModel.closed.model).boundary M = ∅ :=
      ModelWithCorners.Boundaryless.boundary_eq_empty
    rw [h, measure_empty]
  | withBoundary => exact Analysis.Integration.Measure.riemannianVolumeMeasure_boundary_eq_zero g

theorem measurableSet_borel_of_prod {S : Set (Topology.Torus × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet[borel (Topology.Torus × ℝ)] S := by
  rwa [BorelSpace.measurable_eq (α := Topology.Torus × ℝ)] at hS

theorem cuspMeasure_height_zero_eq_zero (gT : SmoothRiemannianMetric torusModel Topology.Torus)
    {S : Set (Topology.Torus × ℝ)} (hS : ∀ p ∈ S, p.2 = 0) :
    ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT)
        volume).withDensity fun p => ENNReal.ofReal (Real.exp (-p.2))) S = 0 := by
  have hsub : S ⊆ univ ×ˢ {0} := fun p hp => ⟨mem_univ _, hS p hp⟩
  have h0 : (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _ (riemannianVolumeMeasure torusModel Topology.Torus gT)
      volume) (univ ×ˢ {0}) = 0 := by
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact withDensity_absolutelyContinuous _ _ (measure_mono_null hsub h0)

theorem CuspEmbedding.volume_transfer (e : CuspEmbedding W g K δ X) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    {S : Set (Topology.Torus × ℝ)} (hS : MeasurableSet[borel (Topology.Torus × ℝ)] S)
    (hSd : ∀ p ∈ S, 0 ≤ p.2 ∧ p.2 < cuspDepth) :
    let μH := (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
      (riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric) volume).withDensity
        fun p => ENNReal.ofReal (Real.exp (-p.2))
    let T : Set W.Carrier := e.toFun '' ((fun p : Topology.Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S)
    ENNReal.ofReal ((1 - δ) ^ ((3 : ℝ) / 2)) * μH S ≤
        riemannianVolumeMeasure W.model W.Carrier g T ∧
      riemannianVolumeMeasure W.model W.Carrier g T ≤
        ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) * μH S := by
  intro μH T
  set L : Topology.Torus × ℝ → CuspHalfSpace := fun p => (p.1, halfSpaceOneLift p.2) with hL
  set Sp := S ∩ {p : Topology.Torus × ℝ | 0 < p.2} with hSp
  set S0 := S ∩ {p : Topology.Torus × ℝ | p.2 = 0} with hS0
  have hSp_m : MeasurableSet[borel (Topology.Torus × ℝ)] Sp :=
    measurableSet_borel_of_prod ((measurableSet_prod_of_borel hS).inter
      (measurableSet_lt measurable_const measurable_snd))
  have hpos := e.volume_transfer_of_pos hδ0 hδ hSp_m fun p hp => ⟨hp.2, (hSd p hp.1).2⟩
  have hsplit : S ⊆ Sp ∪ S0 := by
    intro p hp
    rcases (hSd p hp).1.lt_or_eq with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h.symm⟩
  have hμ0 : μH S0 = 0 := cuspMeasure_height_zero_eq_zero _ fun p hp => hp.2
  have hμ : μH S = μH Sp := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc μH S ≤ μH (Sp ∪ S0) := measure_mono hsplit
      _ ≤ μH Sp + μH S0 := measure_union_le _ _
      _ = μH Sp := by rw [hμ0, add_zero]
  have hT0 : e.toFun '' (L '' S0) ⊆ W.model.boundary W.Carrier := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hd : L p ∈ cuspDomain := by
      change max p.2 0 < cuspDepth
      rw [hp.2, max_self]
      norm_num [cuspDepth]
    refine (e.boundary_preimage hd).mpr ?_
    change max p.2 0 = 0
    rw [hp.2, max_self]
  have hvol0 : riemannianVolumeMeasure W.model W.Carrier g (e.toFun '' (L '' S0)) = 0 :=
    measure_mono_null hT0 (riemannianVolumeMeasure_boundary_carrierModel_eq_zero W.kind g)
  have hTsplit : T ⊆ e.toFun '' (L '' Sp) ∪ e.toFun '' (L '' S0) := by
    rw [← image_union, ← image_union]
    exact image_mono (image_mono hsplit)
  have hTp : e.toFun '' (L '' Sp) ⊆ T := image_mono (image_mono inter_subset_left)
  have hvol : riemannianVolumeMeasure W.model W.Carrier g T =
      riemannianVolumeMeasure W.model W.Carrier g (e.toFun '' (L '' Sp)) := by
    refine le_antisymm ?_ (measure_mono hTp)
    calc riemannianVolumeMeasure W.model W.Carrier g T
        ≤ riemannianVolumeMeasure W.model W.Carrier g
          (e.toFun '' (L '' Sp) ∪ e.toFun '' (L '' S0)) := measure_mono hTsplit
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [hvol0, add_zero]
  rw [hμ, hvol]
  exact hpos

end DifferentialGeometry.Geometry.Collapse

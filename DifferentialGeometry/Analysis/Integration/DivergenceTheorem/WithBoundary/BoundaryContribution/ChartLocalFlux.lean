module

public import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
public import DifferentialGeometry.Analysis.Calculus.Trace
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.HalfSpace
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Global
public import DifferentialGeometry.Analysis.Integration.Measure.Boundary
public import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
public import DifferentialGeometry.Analysis.Integration.Measure.SurfaceFlux

@[expose] public section

section

open MeasureTheory Set Filter
open scoped Topology

local instance EuclideanHalfSpace.euclideanMeasurableSpace (n : Nat) :
    MeasurableSpace (EuclideanSpace Real (Fin (n + 1))) := borel _
local instance EuclideanHalfSpace.euclideanBorelSpace (n : Nat) :
    BorelSpace (EuclideanSpace Real (Fin (n + 1))) := ⟨rfl⟩

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Integration.Measure.Chart

private noncomputable def euclideanTailHead (n : Nat) :
    EuclideanSpace Real (Fin (n + 1)) ≃L[Real] ((Fin n → Real) × Real) :=
  (EuclideanSpace.equiv (Fin (n + 1)) Real).trans
    ((Fin.consEquivL Real (fun _ : Fin (n + 1) => Real)).symm.trans
      (ContinuousLinearEquiv.prodComm Real Real (Fin n → Real)))

private theorem euclideanTailHead_symm_apply (n : Nat) (p : (Fin n → Real) × Real) :
    (euclideanTailHead n).symm p = WithLp.toLp 2 (Fin.cons p.2 p.1) := rfl

theorem integral_trace_fderivWithin_euclidean_half_space_of_hasCompactSupport
    {n : Nat} {a : Real}
    {u : EuclideanSpace Real (Fin (n + 1)) → EuclideanSpace Real (Fin (n + 1))}
    (hu : ContDiffOn Real 1 u {x | a ≤ x 0}) (hcs : HasCompactSupport u) :
    ∫ x in {x | a < x 0}, LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
        (fderivWithin Real u {x | a ≤ x 0} x).toLinearMap
        ∂(modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) =
      -((Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1))))) volume •
        ∫ z : Fin n → Real, u (WithLp.toLp 2 (Fin.cons a z)) 0) := by
  let e := euclideanTailHead n
  let v : ((Fin n → Real) × Real) → (Fin n → Real) × Real := e ∘ u ∘ e.symm
  have hpre : e.symm ⁻¹' {x | a ≤ x 0} = univ ×ˢ Ici a := by
    ext p
    simp [e, euclideanTailHead_symm_apply]
  have hv : ContDiffOn Real 1 v (univ ×ˢ Ici a) := by
    apply e.contDiff.comp_contDiffOn
    apply hu.comp e.symm.contDiff.contDiffOn
    intro p hp
    rw [← hpre] at hp
    exact hp
  have hvcs : HasCompactSupport v :=
    (hcs.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding).comp_left e.map_zero
  have hflux := integral_trace_fderivWithin_half_space_of_hasCompactSupport
    (mu := (volume : Measure (Fin n → Real))) hv hvcs
  rw [Integration.Measure.integral_modelHaar_half_space_eq_integral_prod]
  have htrace : ∀ᵐ p ∂((volume : Measure (Fin n → Real)).prod (volume.restrict (Ioi a))),
      LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
          (fderivWithin Real u {x | a ≤ x 0} (WithLp.toLp 2 (Fin.cons p.2 p.1))).toLinearMap =
        LinearMap.trace Real ((Fin n → Real) × Real)
          (fderivWithin Real v (univ ×ˢ Ici a) p).toLinearMap := by
    have hmem : ∀ᵐ p ∂((volume : Measure (Fin n → Real)).prod (volume.restrict (Ioi a))),
        p.2 ∈ Ioi a := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).mpr
      filter_upwards with z
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hmem] with p hp
    have hps : p ∈ univ ×ˢ Ici a := ⟨mem_univ _, mem_Ici.mpr (mem_Ioi.mp hp).le⟩
    have hdiff : UniqueDiffWithinAt Real (e.symm ⁻¹' {x | a ≤ x 0}) p := by
      rw [hpre]
      exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici a) p hps
    have h := trace_fderivWithin_conj (u := u) e hdiff
    rw [hpre] at h
    exact h.symm
  rw [integral_congr_ae htrace, hflux, smul_neg]
  rfl

theorem integral_mul_trace_fderivWithin_add_fderivWithin_euclidean_half_space_of_hasCompactSupport
    {n : Nat} {a : Real}
    {phi : EuclideanSpace Real (Fin (n + 1)) → Real}
    {u : EuclideanSpace Real (Fin (n + 1)) → EuclideanSpace Real (Fin (n + 1))}
    (hphi : ContDiffOn Real 1 phi {x | a ≤ x 0})
    (hu : ContDiffOn Real 1 u {x | a ≤ x 0})
    (hcs : HasCompactSupport (fun x => phi x • u x)) :
    ∫ x in {x | a < x 0}, phi x *
        LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
          (fderivWithin Real u {x | a ≤ x 0} x).toLinearMap +
        fderivWithin Real phi {x | a ≤ x 0} x (u x)
        ∂(modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) =
      -((Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1))))) volume •
        ∫ z : Fin n → Real, phi (WithLp.toLp 2 (Fin.cons a z)) *
          u (WithLp.toLp 2 (Fin.cons a z)) 0) := by
  have h := integral_trace_fderivWithin_euclidean_half_space_of_hasCompactSupport
    (hphi.smul hu) hcs
  convert h using 1
  · apply integral_congr_ae
    have hopen : IsOpen {x : EuclideanSpace Real (Fin (n + 1)) | a < x 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hxs : x ∈ {x : EuclideanSpace Real (Fin (n + 1)) | a ≤ x 0} := le_of_lt hx
    have hdiff : UniqueDiffWithinAt Real {x : EuclideanSpace Real (Fin (n + 1)) | a ≤ x 0} x :=
      (hopen.uniqueDiffWithinAt hx).mono (fun y h => show a ≤ y 0 from le_of_lt h)
    rw [fderivWithin_smul hdiff (hphi.differentiableOn one_ne_zero x hxs)
      (hu.differentiableOn one_ne_zero x hxs)]
    change _ = LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
      (phi x • (fderivWithin Real u {x | a ≤ x 0} x).toLinearMap +
        (fderivWithin Real phi {x | a ≤ x 0} x).toLinearMap.smulRight (u x))
    rw [map_add, map_smul, LinearMap.trace_smulRight]
    rfl
  · rfl

theorem integration_by_parts_euclidean_half_space_withDensity
    {n : Nat} {a : Real}
    {phi rho : EuclideanSpace Real (Fin (n + 1)) → Real}
    {u : EuclideanSpace Real (Fin (n + 1)) → EuclideanSpace Real (Fin (n + 1))}
    (hphi : ContDiffOn Real 1 phi {x | a ≤ x 0})
    (hrho : AEMeasurable rho
      ((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict {x | a < x 0}))
    (hu : ContDiffOn Real 1 (fun x => rho x • u x) {x | a ≤ x 0})
    (hpos : ∀ᵐ x ∂((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict
      {x | a < x 0}), 0 < rho x)
    (hcs : HasCompactSupport (fun x => phi x • (rho x • u x))) :
    ∫ x, phi x *
        (LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
          (fderivWithin Real (fun y => rho y • u y) {x | a ≤ x 0} x).toLinearMap / rho x) +
        fderivWithin Real phi {x | a ≤ x 0} x (u x)
        ∂((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict
          {x | a < x 0}).withDensity (fun x => ENNReal.ofReal (rho x)) =
      -((Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1))))) volume •
        ∫ z : Fin n → Real, phi (WithLp.toLp 2 (Fin.cons a z)) *
          rho (WithLp.toLp 2 (Fin.cons a z)) * u (WithLp.toLp 2 (Fin.cons a z)) 0) := by
  have h := integral_mul_trace_fderivWithin_add_fderivWithin_euclidean_half_space_of_hasCompactSupport
    hphi hu hcs
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hrho.ennreal_ofReal
    (by filter_upwards with x; exact ENNReal.ofReal_lt_top) _]
  calc
    _ = ∫ x in {x | a < x 0}, phi x *
        LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
          (fderivWithin Real (fun y => rho y • u y) {x | a ≤ x 0} x).toLinearMap +
        fderivWithin Real phi {x | a ≤ x 0} x (rho x • u x)
        ∂(modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) := by
      apply integral_congr_ae
      filter_upwards [hpos] with x hx
      rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul, map_smul, smul_eq_mul, mul_add]
      congr 1
      rw [mul_left_comm, mul_div_cancel₀ _ hx.ne']
    _ = _ := by simpa only [PiLp.smul_apply, smul_eq_mul, mul_assoc] using h

theorem integral_trace_fderivWithin_withDensity_euclidean_half_space_of_hasCompactSupport
    {n : Nat} {a : Real}
    {rho : EuclideanSpace Real (Fin (n + 1)) → Real}
    {u : EuclideanSpace Real (Fin (n + 1)) → EuclideanSpace Real (Fin (n + 1))}
    (hrho : AEMeasurable rho
      ((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict {x | a < x 0}))
    (hu : ContDiffOn Real 1 (fun x => rho x • u x) {x | a ≤ x 0})
    (hpos : ∀ᵐ x ∂((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict
      {x | a < x 0}), 0 < rho x)
    (hcs : HasCompactSupport (fun x => rho x • u x)) :
    ∫ x, LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
        (fderivWithin Real (fun y => rho y • u y) {x | a ≤ x 0} x).toLinearMap / rho x
        ∂((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict
          {x | a < x 0}).withDensity (fun x => ENNReal.ofReal (rho x)) =
      -((Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1))))) volume •
        ∫ z : Fin n → Real, rho (WithLp.toLp 2 (Fin.cons a z)) *
          u (WithLp.toLp 2 (Fin.cons a z)) 0) := by
  have h := integration_by_parts_euclidean_half_space_withDensity
    (phi := fun _ => 1) contDiffOn_const hrho hu hpos (by simpa only [one_smul] using hcs)
  simpa using h

theorem integral_trace_fderivWithin_euclidean_half_space_inter_of_hasCompactSupport
    {n : Nat} {a : Real}
    {U : Set (EuclideanSpace Real (Fin (n + 1)))}
    {u : EuclideanSpace Real (Fin (n + 1)) → EuclideanSpace Real (Fin (n + 1))}
    (hU : IsOpen U) (hu : ContDiffOn Real 1 u (U ∩ {x | a ≤ x 0}))
    (hcs : HasCompactSupport u) (hsupp : tsupport u ∩ {x | a ≤ x 0} ⊆ U) :
    ∫ x in U ∩ {x | a < x 0},
        LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
          (fderivWithin Real u (U ∩ {x | a ≤ x 0}) x).toLinearMap
        ∂(modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) =
      -((Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1))))) volume •
        ∫ z : Fin n → Real, u (WithLp.toLp 2 (Fin.cons a z)) 0) := by
  have h := integral_trace_fderivWithin_euclidean_half_space_of_hasCompactSupport
    (hu.contDiffOn_of_tsupport_subset hU hsupp) hcs
  rw [← Measure.restrict_restrict hU.measurableSet, ← integral_indicator
    hU.measurableSet]
  refine (integral_congr_ae ?_).trans h
  have hopen : IsOpen {x : EuclideanSpace Real (Fin (n + 1)) | a < x 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU, inter_comm U, fderivWithin_inter (hU.mem_nhds hxU)]
  · rw [indicator_of_notMem hxU]
    have hxcs : x ∉ tsupport u := fun hxcs =>
      hxU (hsupp ⟨hxcs, show a ≤ x 0 from le_of_lt hx⟩)
    have hnhds : {x : EuclideanSpace Real (Fin (n + 1)) | a ≤ x 0} ∈ 𝓝 x :=
      mem_of_superset (hopen.mem_nhds hx) (fun y hy => show a ≤ y 0 from le_of_lt hy)
    rw [fderivWithin_of_mem_nhds hnhds, fderiv_of_notMem_tsupport Real hxcs]
    simp

theorem integration_by_parts_euclidean_half_space_inter_withDensity
    {n : Nat} {a : Real}
    {U : Set (EuclideanSpace Real (Fin (n + 1)))}
    {phi rho : EuclideanSpace Real (Fin (n + 1)) → Real}
    {u : EuclideanSpace Real (Fin (n + 1)) → EuclideanSpace Real (Fin (n + 1))}
    (hU : IsOpen U) (hphi : ContDiffOn Real 1 phi (U ∩ {x | a ≤ x 0}))
    (hrho : AEMeasurable rho
      ((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict (U ∩ {x | a < x 0})))
    (hu : ContDiffOn Real 1 (fun x => rho x • u x) (U ∩ {x | a ≤ x 0}))
    (hpos : ∀ᵐ x ∂((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict
      (U ∩ {x | a < x 0})), 0 < rho x)
    (hcs : HasCompactSupport (fun x => phi x • (rho x • u x)))
    (hsupp : tsupport (fun x => phi x • (rho x • u x)) ∩ {x | a ≤ x 0} ⊆ U) :
    ∫ x, phi x *
        (LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
          (fderivWithin Real (fun y => rho y • u y) (U ∩ {x | a ≤ x 0}) x).toLinearMap /
            rho x) + fderivWithin Real phi (U ∩ {x | a ≤ x 0}) x (u x)
        ∂((modelHaar (E := EuclideanSpace Real (Fin (n + 1)))).restrict
          (U ∩ {x | a < x 0})).withDensity (fun x => ENNReal.ofReal (rho x)) =
      -((Measure.addHaarScalarFactor
        (modelHaar (E := EuclideanSpace Real (Fin (n + 1))))) volume •
        ∫ z : Fin n → Real, phi (WithLp.toLp 2 (Fin.cons a z)) *
          rho (WithLp.toLp 2 (Fin.cons a z)) * u (WithLp.toLp 2 (Fin.cons a z)) 0) := by
  have h := integral_trace_fderivWithin_euclidean_half_space_inter_of_hasCompactSupport
    hU (hphi.smul hu) hcs hsupp
  rw [integral_withDensity_eq_integral_toReal_smul₀ hrho.ennreal_ofReal
    (by filter_upwards with x; exact ENNReal.ofReal_lt_top) _]
  have heq : (∫ x in U ∩ {x | a < x 0}, rho x •
      (phi x * (LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
        (fderivWithin Real (fun y => rho y • u y) (U ∩ {x | a ≤ x 0}) x).toLinearMap /
          rho x) + fderivWithin Real phi (U ∩ {x | a ≤ x 0}) x (u x))
      ∂(modelHaar (E := EuclideanSpace Real (Fin (n + 1))))) =
      ∫ x in U ∩ {x | a < x 0},
        LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
          (fderivWithin Real (fun y => phi y • (rho y • u y))
            (U ∩ {x | a ≤ x 0}) x).toLinearMap
        ∂(modelHaar (E := EuclideanSpace Real (Fin (n + 1)))) := by
    apply integral_congr_ae
    have hopen : IsOpen (U ∩ {x : EuclideanSpace Real (Fin (n + 1)) | a < x 0}) :=
      hU.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
    filter_upwards [hpos, ae_restrict_mem hopen.measurableSet] with x hx hxU
    have hxs : x ∈ U ∩ {x : EuclideanSpace Real (Fin (n + 1)) | a ≤ x 0} :=
      ⟨hxU.1, show a ≤ x 0 from le_of_lt hxU.2⟩
    have hdiff : UniqueDiffWithinAt Real
        (U ∩ {x : EuclideanSpace Real (Fin (n + 1)) | a ≤ x 0}) x :=
      (hopen.uniqueDiffWithinAt hxU).mono
        (fun y hy => ⟨hy.1, show a ≤ y 0 from le_of_lt hy.2⟩)
    rw [fderivWithin_fun_smul hdiff (hphi.differentiableOn one_ne_zero x hxs)
      (hu.differentiableOn one_ne_zero x hxs)]
    change _ = LinearMap.trace Real (EuclideanSpace Real (Fin (n + 1)))
      (phi x • (fderivWithin Real (fun y => rho y • u y) (U ∩ {x | a ≤ x 0}) x).toLinearMap +
        (fderivWithin Real phi (U ∩ {x | a ≤ x 0}) x).toLinearMap.smulRight (rho x • u x))
    rw [map_add, map_smul, LinearMap.trace_smulRight, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_add]
    congr 1
    rw [mul_left_comm, mul_div_cancel₀ _ hx.ne']
  calc
    _ = _ := integral_congr_ae (by
      filter_upwards [hpos] with x hx
      rw [ENNReal.toReal_ofReal hx.le])
    _ = _ := heq
    _ = _ := by simpa only [Pi.smul_def', PiLp.smul_apply, smul_eq_mul, mul_assoc] using h

end DifferentialGeometry.Analysis

end

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution

open DifferentialGeometry.Analysis.Integration.Measure.Chart

variable {n : Nat} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ M]

local notation "J" => modelWithCornersEuclideanHalfSpace (n + 1)
local notation "V" => EuclideanSpace Real (Fin (n + 1))

local instance instMeasurableSpaceChartLocalFlux : MeasurableSpace V := borel _
local instance instBorelSpaceChartLocalFlux : BorelSpace V := ⟨rfl⟩

theorem integral_chartDensity_mul_localDivergenceWithin_add_tangentSectionAction_eq_face
    (g : SmoothRiemannianMetric J M) (alpha : M)
    (X : Cₛ^∞⟮J; V, (TangentSpace J : M → Type _)⟯)
    {f : M → Real} (hf : ContMDiff J 𝓘(Real) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (chartAt (EuclideanHalfSpace (n + 1)) alpha).source) :
    ∫ y in (extChartAt J alpha).target, chartDensityOnE g alpha y *
        (f ((extChartAt J alpha).symm y) *
          Divergence.localDivergenceWithin g alpha X ((extChartAt J alpha).symm y) +
            DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction X f ((extChartAt J alpha).symm y)) ∂modelHaar =
      -((MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := V)) volume : Real) *
        ∫ z : Fin n → Real,
          DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := J) alpha f (WithLp.toLp 2 (Fin.cons 0 z)) *
          chartDensityOnE g alpha (WithLp.toLp 2 (Fin.cons 0 z)) *
          ((trivializationAt V (TangentSpace J) alpha)
            ⟨(extChartAt J alpha).symm (WithLp.toLp 2 (Fin.cons 0 z)),
              X ((extChartAt J alpha).symm (WithLp.toLp 2 (Fin.cons 0 z)))⟩).2 0) := by
  let U : Set V := (modelWithCornersEuclideanHalfSpace (n + 1)).symm ⁻¹'
    (chartAt (EuclideanHalfSpace (n + 1)) alpha).target
  let rho : V → Real := chartDensityOnE g alpha
  let phi : V → Real := DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := J) alpha f
  let u : V → V := fun y => ((trivializationAt V (TangentSpace J) alpha)
    ⟨(extChartAt J alpha).symm y, X ((extChartAt J alpha).symm y)⟩).2
  have hU : IsOpen U :=
    (chartAt (EuclideanHalfSpace (n + 1)) alpha).open_target.preimage
      (modelWithCornersEuclideanHalfSpace (n + 1)).continuous_symm
  have htarget : (extChartAt J alpha).target = U ∩ {y : V | 0 ≤ y 0} := by
    rw [extChartAt_target, range_modelWithCornersEuclideanHalfSpace]
  have hopen : IsOpen (U ∩ {y : V | 0 < y 0}) :=
    hU.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  have hsub : U ∩ {y : V | 0 < y 0} ⊆ (extChartAt J alpha).target := by
    rw [htarget]
    exact fun y hy => ⟨hy.1, show 0 ≤ y 0 from le_of_lt hy.2⟩
  have hphi : ContDiffOn Real 1 phi (U ∩ {y : V | 0 ≤ y 0}) := by
    rw [← htarget]
    exact (DifferentialGeometry.Geometry.Operator.chartPullZero_contDiffOn alpha hf).of_le (by simp)
  have hu : ContDiffOn Real 1 (fun y => rho y • u y) (U ∩ {y : V | 0 ≤ y 0}) := by
    rw [← htarget]
    let b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis V
    have heq : (fun y => rho y • u y) = fun y =>
        ∑ i, (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE alpha X i y * chartDensityOnE g alpha y) • b i := by
      funext y
      rw [← b.sum_repr (rho y • u y)]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simp only [rho, u, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    rw [heq]
    exact (ContDiffOn.sum fun i _ =>
      (Local.chartCoeffOnE_mul_chartDensityOnE_contDiffOn g alpha X i).smul contDiffOn_const).of_le (by simp)
  have hrho : AEMeasurable rho
      ((modelHaar (E := V)).restrict (U ∩ {y : V | 0 < y 0})) :=
    ((chartDensityOnE_contDiffOn g alpha).continuousOn.mono hsub).aemeasurable hopen.measurableSet
  have hpos : ∀ᵐ y ∂((modelHaar (E := V)).restrict (U ∩ {y : V | 0 < y 0})), 0 < rho y := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with y hy
    exact chartDensity_pos g alpha (by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
      simpa only [extChartAt_source] using (extChartAt J alpha).map_target (hsub hy))
  have hphic : HasCompactSupport phi := DifferentialGeometry.Geometry.Operator.hasCompactSupport_chartPullZero alpha hc hs
  have hcs : HasCompactSupport (fun y => phi y • (rho y • u y)) := hphic.smul_right
  have hsupp : tsupport (fun y => phi y • (rho y • u y)) ∩ {y : V | 0 ≤ y 0} ⊆ U := by
    intro y hy
    have hyt := DifferentialGeometry.Geometry.Operator.tsupport_chartPullZero_subset_target alpha hc hs
      (tsupport_smul_subset_left phi (fun z => rho z • u z) hy.1)
    rw [htarget] at hyt
    exact hyt.1
  have hflux :=
    integration_by_parts_euclidean_half_space_inter_withDensity
      hU hphi hrho hu hpos hcs hsupp
  rw [integral_withDensity_eq_integral_toReal_smul₀ hrho.ennreal_ofReal
    (by filter_upwards with y; exact ENNReal.ofReal_lt_top) _] at hflux
  have hzero : (modelHaar (E := V)) {y : V | y 0 = 0} = 0 := by
    simpa only [DifferentialGeometry.Geometry.Boundary.Model.frontier_range_modelWithCornersEuclideanHalfSpace_eq]
      using (Integration.Measure.modelHaar_frontier_range_eq_zero (I := J))
  have hae : (extChartAt J alpha).target =ᵐ[modelHaar] (U ∩ {y : V | 0 < y 0} : Set V) := by
    rw [htarget]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with y hy
    change y 0 ≠ 0 at hy
    change (y ∈ U ∧ 0 ≤ y 0) ↔ (y ∈ U ∧ 0 < y 0)
    exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h (Ne.symm hy), le_of_lt⟩
  rw [setIntegral_congr_set hae]
  calc
    _ = ∫ y in U ∩ {y : V | 0 < y 0},
        (ENNReal.ofReal (rho y)).toReal •
          (phi y * (LinearMap.trace Real V
            (fderivWithin Real (fun z => rho z • u z) (U ∩ {z : V | 0 ≤ z 0}) y).toLinearMap /
              rho y) + fderivWithin Real phi (U ∩ {z : V | 0 ≤ z 0}) y (u y))
        ∂modelHaar := by
      apply setIntegral_congr_fun hopen.measurableSet
      intro y hy
      dsimp only
      have hyt := hsub hy
      have hys := (extChartAt J alpha).map_target hyt
      have hys' : (extChartAt J alpha).symm y ∈
          (chartAt (EuclideanHalfSpace (n + 1)) alpha).source := by
        simpa only [extChartAt_source] using hys
      have hybase : (extChartAt J alpha).symm y ∈
          (trivializationAt V (TangentSpace J) alpha).baseSet := by
        rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
        exact hys'
      have hrp : 0 < rho y := chartDensity_pos g alpha hybase
      rw [ENNReal.toReal_ofReal hrp.le, smul_eq_mul, ← htarget]
      have hdiv := Divergence.localDivergenceWithin_eq_trace_fderivWithin g alpha X hys'
      rw [(extChartAt J alpha).right_inv hyt] at hdiv
      rw [hdiv]
      have hact := DifferentialGeometry.Geometry.Operator.tangentSectionAction_eq_fderivWithin_scalarOnE alpha X hys'
        (hf.mdifferentiableAt (by simp))
      rw [(extChartAt J alpha).right_inv hyt] at hact
      rw [hact, Trivialization.continuousLinearMapAt_apply_of_mem Real _ hybase]
      have hderiv : fderivWithin Real phi (extChartAt J alpha).target y =
          fderivWithin Real (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := J) alpha f) (extChartAt J alpha).target y :=
        fderivWithin_congr' (fun z hz => DifferentialGeometry.Geometry.Operator.chartPullZero_mem alpha f hz) hyt
      rw [hderiv, show phi y = f ((extChartAt J alpha).symm y) from DifferentialGeometry.Geometry.Operator.chartPullZero_mem alpha f hyt]
      rfl
    _ = _ := hflux

variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_mul_localDivergenceWithin_add_tangentSectionAction_eq_surfaceMeasure_flux
    (g : SmoothRiemannianMetric J M) (alpha : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M)
    (X : Cₛ^∞⟮J; V, (TangentSpace J : M → Type _)⟯)
    {f : M → Real} (hf : ContMDiff J 𝓘(Real) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source) :
    ∫ x, f x * Divergence.localDivergenceWithin g (alpha : M) X x + DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction X f x
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := J) (M := M) g =
      ∫ x, f (x : M) * g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (M := M) g x) (X (x : M))
        ∂DifferentialGeometry.Geometry.Boundary.surfaceMeasure g := by
  let F : M → Real := fun x =>
    f x * Divergence.localDivergenceWithin g (alpha : M) X x + DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction X f x
  have hactzero (x : M) (hx : x ∉ tsupport f) : DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction X f x = 0 := by
    change mfderiv J 𝓘(Real) f x (X x) = 0
    rw [(notMem_tsupport_iff_eventuallyEq.mp hx).mfderiv_eq]
    change mfderiv J 𝓘(Real) (fun _ : M => (0 : Real)) x (X x) = 0
    rw [mfderiv_const]
    rfl
  have hzero (x : M) (hx : x ∉ tsupport f) : F x = 0 := by
    dsimp only [F]
    rw [image_eq_zero_of_notMem_tsupport hx, hactzero x hx, zero_mul, zero_add]
  have hFs : tsupport F ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    by_contra hxf
    exact hx (hzero x hxf)
  have hFc : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport F) hFs
  have hFsource : tsupport F ⊆ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source :=
    hFs.trans hs
  have hFcont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source
    · exact (hf.continuous.continuousAt.mul
        ((Divergence.localDivergenceWithin_continuousOn g (alpha : M) X).continuousAt
          ((chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).open_source.mem_nhds hx))).add
          (DifferentialGeometry.Geometry.Operator.tangentSectionAction_contMDiff X hf).continuous.continuousAt
    · have hxF : x ∉ tsupport F := fun h => hx (hFsource h)
      exact continuousAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hxF)
  change (∫ x, F x ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := J) (M := M) g) = _
  rw [Integration.Measure.integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    g (alpha : M) hFc hFsource hFcont.measurable.aestronglyMeasurable]
  change (∫ y in (extChartAt J (alpha : M)).target, chartDensityOnE g (alpha : M) y *
    (f ((extChartAt J (alpha : M)).symm y) *
      Divergence.localDivergenceWithin g (alpha : M) X ((extChartAt J (alpha : M)).symm y) +
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction X f ((extChartAt J (alpha : M)).symm y)) ∂modelHaar) = _
  rw [integral_chartDensity_mul_localDivergenceWithin_add_tangentSectionAction_eq_face
    g (alpha : M) X hf hc hs]
  exact (Integration.Measure.integral_surfaceMeasure_flux_eq_neg_integral_chartPullZero
    g alpha X hf.continuous hc hs).symm

theorem integration_by_parts_of_tsupport_subset_boundary_chart
    (g : SmoothRiemannianMetric J M) (alpha : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold J M)
    (X : Cₛ^∞⟮J; V, (TangentSpace J : M → Type _)⟯)
    {f : M → Real} (hf : ContMDiff J 𝓘(Real) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (chartAt (EuclideanHalfSpace (n + 1)) (alpha : M)).source) :
    ∫ x, f x * Divergence.divergenceGWithBoundary g X x + DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction X f x
        ∂Integration.Measure.Riemannian.riemannianVolumeMeasure (I := J) (M := M) g =
      ∫ x, f (x : M) * g.inner (x : M) (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (M := M) g x) (X (x : M))
        ∂DifferentialGeometry.Geometry.Boundary.surfaceMeasure g := by
  rw [← integral_mul_localDivergenceWithin_add_tangentSectionAction_eq_surfaceMeasure_flux
    g alpha X hf hc hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f x = 0
  · simp only [hx, zero_mul]
  · rw [Divergence.voss_weyl_divergence_with_boundary_formula g (alpha : M) X
      (hs (subset_tsupport f hx))]

end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution

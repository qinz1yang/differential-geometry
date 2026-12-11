module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterValidity
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.VolumePushforward
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.ParamDensity
public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement
public import DifferentialGeometry.Geometry.Collapse.ClosedCutGeometry
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossSymmetry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u v

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [T2Space M₀]
  [SigmaCompactSpace M₀]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance measurableModelSpaceBQ3 : MeasurableSpace E := borel E
private local instance borelModelSpaceBQ3 : BorelSpace E := ⟨rfl⟩
private local instance measurableSourceBQ3 : MeasurableSpace M₀ := borel M₀
private local instance borelSourceBQ3 : BorelSpace M₀ := ⟨rfl⟩
local instance measurableTarget : MeasurableSpace M := borel M
private local instance borelTargetBQ3 : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_preimage_patch (g : SmoothRiemannianMetric I M)
    (ψ : M₀ ≃ₘ⟮I₀, I⟯ M) (α : M) {B : Set M} (hB : MeasurableSet B)
    (hBs : B ⊆ (chartAt H α).source ∩ I.interior M) :
    riemannianVolumeMeasure I₀ M₀ (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) (ψ ⁻¹' B) =
      riemannianVolumeMeasure I M g B := by
  have hUo : IsOpen (interior (extChartAt I α).target) := isOpen_interior
  have hUt : interior (extChartAt I α).target ⊆ (extChartAt I α).target := interior_subset
  have hf : ContMDiffOn 𝓘(ℝ, E) I 1 (extChartAt I α).symm (interior (extChartAt I α).target) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) α).mono hUt).of_le (by exact_mod_cast le_top)
  obtain ⟨K, hKdef⟩ : ∃ K : Set E, K = interior (extChartAt I α).target ∩
      (extChartAt I α).symm ⁻¹' B := ⟨_, rfl⟩
  have hK : MeasurableSet K := by
    rw [hKdef, ← Subtype.image_preimage_coe]
    exact hUo.measurableSet.subtype_image (hf.continuousOn.domRestrict.measurable hB)
  have hKU : K ⊆ interior (extChartAt I α).target := hKdef ▸ inter_subset_left
  have hinj : InjOn (extChartAt I α).symm K := (extChartAt I α).symm.injOn.mono (hKU.trans hUt)
  have himg : (extChartAt I α).symm '' K = B := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hKdef] at hz
      exact hz.2
    · intro hx
      obtain ⟨hxs, hxi⟩ := hBs hx
      have hxs' : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
      refine ⟨extChartAt I α x, ?_, (extChartAt I α).left_inv hxs'⟩
      rw [hKdef]
      refine ⟨(I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H α)
        hxs).mp hxi, ?_⟩
      change (extChartAt I α).symm (extChartAt I α x) ∈ B
      rw [(extChartAt I α).left_inv hxs']
      exact hx
  have hf₀ : ContMDiffOn 𝓘(ℝ, E) I₀ 1 (ψ.symm ∘ (extChartAt I α).symm)
      (interior (extChartAt I α).target) :=
    (ψ.symm.contMDiff.of_le (by exact_mod_cast le_top)).comp_contMDiffOn hf
  have hinj₀ : InjOn (ψ.symm ∘ (extChartAt I α).symm) K := ψ.symm.injective.comp_injOn hinj
  have himg₀ : (ψ.symm ∘ (extChartAt I α).symm) '' K = ψ ⁻¹' B := by
    rw [image_comp, himg]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, Diffeomorph.apply_symm_apply] using hy
    · intro hx
      exact ⟨ψ x, hx, ψ.symm_apply_apply x⟩
  have h1 := Analysis.Integration.Measure.Parametric.riemannianVolumeMeasure_image_eq g hUo hK hKU hf hinj
  have h2 := Analysis.Integration.Measure.Parametric.riemannianVolumeMeasure_image_eq (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) hUo hK hKU
    hf₀ hinj₀
  rw [himg] at h1
  rw [himg₀, paramDensity_pullbackMetricCross] at h2
  rw [h1, h2]

end Volume

variable {W₀ : CompactCarrier.{v}} {W : CompactCarrier.{u}}

theorem cuspMetricError_pullback (g : SmoothRiemannianMetric W.model W.Carrier)
    (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier) (Hc : HyperbolicCusp)
    (f : CuspHalfSpace → W.Carrier) :
    cuspMetricError (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) Hc (ψ.symm ∘ f) =
      cuspMetricError g Hc f := by
  funext p
  unfold cuspMetricError
  rw [localPullInner_pullbackMetricCross_symm_comp]

def CuspEmbedding.pullback {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    {X : Set W.Carrier} (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (e : CuspEmbedding W g K δ X) :
    CuspEmbedding W₀ (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) K δ (ψ ⁻¹' X) where
  cusp := e.cusp
  toFun := ψ.symm ∘ e.toFun
  contMDiffOn := (ψ.symm.contMDiff.of_le (by exact_mod_cast le_top)).comp_contMDiffOn e.contMDiffOn
  isEmbedding := ψ.symm.toHomeomorph.isEmbedding.comp e.isEmbedding
  immersion p hp := by
    have hd : MDifferentiableAt halfCollarModel W.model e.toFun p :=
      ((e.contMDiffOn p hp).contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp p (ψ.symm.contMDiff.mdifferentiableAt (by simp)) hd]
    rw [ContinuousLinearMap.coe_comp]
    exact (ψ.symm.mfderivToContinuousLinearEquiv (by simp) (e.toFun p)).injective.comp
      (e.immersion p hp)
  boundary_image := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      change ψ (ψ.symm (e.toFun (t, halfZero))) ∈ X
      rw [Diffeomorph.apply_symm_apply]
      exact e.boundary_image.subset ⟨t, rfl⟩
    · intro hx
      obtain ⟨t, ht⟩ := e.boundary_image.symm.subset (show ψ x ∈ X from hx)
      exact ⟨t, by simp only [Function.comp_apply, ht, Diffeomorph.symm_apply_apply]⟩
  boundary_preimage {p} hp := by
    rw [← e.boundary_preimage hp, ← ψ.symm.preimage_boundary (by simp)]
    rfl
  metric_error := by
    unfold cuspMetricErrorBound
    rw [cuspMetricError_pullback]
    exact e.metric_error

def NearlyCuspidalBoundary.pullback {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
    {δ : ℝ} (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier) (B : NearlyCuspidalBoundary W g K δ) :
    NearlyCuspidalBoundary W₀ (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) K δ where
  count := B.count
  count_pos := B.count_pos
  component i := ψ ⁻¹' B.component i
  connected i := ψ.toHomeomorph.isConnected_preimage.mpr (B.connected i)
  closed i := (B.closed i).preimage ψ.continuous
  disjoint i j hij := (B.disjoint hij).preimage ψ
  covers := by rw [← preimage_iUnion, B.covers, ψ.preimage_boundary (by simp)]
  diameter i x hx y hy := by
    rw [riemannianEDistOf_pullbackMetricCross]
    exact B.diameter i _ hx _ hy
  collar i := (B.collar i).pullback ψ

section CarrierVolume

private local instance measurableCarrierBQ3 : MeasurableSpace W.Carrier := borel W.Carrier
private local instance borelCarrierBQ3 : BorelSpace W.Carrier := ⟨rfl⟩
local instance measurableSmallCarrier : MeasurableSpace W₀.Carrier :=
  borel W₀.Carrier
private local instance borelSmallCarrierBQ3 : BorelSpace W₀.Carrier := ⟨rfl⟩

theorem map_riemannianVolumeMeasure_pullbackMetricCross
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier) :
    Measure.map ψ (riemannianVolumeMeasure W₀.model W₀.Carrier
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ)) = riemannianVolumeMeasure W.model W.Carrier g := by
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.map_riemannianVolumeMeasure_pullbackMetricCross g ψ
    (riemannianVolumeMeasure_boundary_carrierModel_eq_zero W.kind g)
    (riemannianVolumeMeasure_boundary_carrierModel_eq_zero W₀.kind
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ))

end CarrierVolume

structure BoundaryCuspModel (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) extends BoundaryModel W g B where
  collar_toFun : ∀ i, (ψ : W₀.Carrier → W.Carrier) ∘ (B₀.collar i).toFun =
    (B.collar (Fin.cast count_eq i)).toFun
  collar_cusp : ∀ i, (B₀.collar i).cusp = (B.collar (Fin.cast count_eq i)).cusp

namespace BoundaryModel

variable {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {B : NearlyCuspidalBoundary W g K δ} (M : BoundaryModel W g B)

private local instance measurableMemberBQ3 : MeasurableSpace W.Carrier := borel W.Carrier
private local instance borelMemberBQ3 : BorelSpace W.Carrier := ⟨rfl⟩
private local instance measurableModelBQ3 : MeasurableSpace M.W₀.Carrier := borel M.W₀.Carrier
private local instance borelModelBQ3 : BorelSpace M.W₀.Carrier := ⟨rfl⟩

theorem edist_eq (a b : M.W₀.Carrier) :
    riemannianEDistOf M.g₀ a b = riemannianEDistOf g (M.ψ a) (M.ψ b) := by
  rw [M.metric_eq]
  exact riemannianEDistOf_pullbackMetricCross g M.ψ a b

theorem inner_eq (x : M.W₀.Carrier) (a b : TangentSpace M.W₀.model x) :
    M.g₀.inner x a b =
      g.inner (M.ψ x) (mfderiv M.W₀.model W.model M.ψ x a)
        (mfderiv M.W₀.model W.model M.ψ x b) := by
  rw [M.metric_eq]
  exact DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner g M.ψ x a b

theorem ball_eq_preimage (p : M.W₀.Carrier) (r : ℝ) :
    riemannianBallOf M.g₀ p r = M.ψ ⁻¹' riemannianBallOf g (M.ψ p) r := by
  ext x
  change riemannianEDistOf M.g₀ p x < ENNReal.ofReal r ↔
    riemannianEDistOf g (M.ψ p) (M.ψ x) < ENNReal.ofReal r
  rw [M.edist_eq]

theorem ballVolume_eq (p : M.W₀.Carrier) (r : ℝ) :
    DifferentialGeometry.Geometry.Measure.ballVolume M.g₀ p r = DifferentialGeometry.Geometry.Measure.ballVolume g (M.ψ p) r := by
  have hmeas : MeasurableSet (riemannianBallOf g (M.ψ p) r) :=
    (isOpen_lt (Comparison.Distance.continuous_riemannianEDist g (M.ψ p)) continuous_const).measurableSet
  rw [DifferentialGeometry.Geometry.Measure.ballVolume, DifferentialGeometry.Geometry.Measure.ballVolume, M.ball_eq_preimage, M.metric_eq,
    ← Measure.map_apply M.ψ.continuous.measurable hmeas,
    map_riemannianVolumeMeasure_pullbackMetricCross]

theorem firstVolumeScale_eq (p : M.W₀.Carrier) (w : ℝ) :
    Comparison.Volume.firstVolumeScale M.g₀ p w = Comparison.Volume.firstVolumeScale g (M.ψ p) w := by
  unfold Comparison.Volume.firstVolumeScale
  simp only [M.ballVolume_eq]

theorem curvatureRadius_eq (p : M.W₀.Carrier) :
    CurvatureRadius.curvatureRadius M.g₀ p = CurvatureRadius.curvatureRadius g (M.ψ p) := by
  have hback : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross M.g₀ M.ψ.symm = g := by
    rw [M.metric_eq, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, Diffeomorph.symm_trans_self,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => iSup_le fun hb => ?_
    apply le_iSup_of_le r
    apply le_iSup_of_le hr
    have hbd : ∀ y ∈ riemannianBallOf g (M.ψ p) r,
        Comparison.SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹) := by
      intro y hy
      have hyS : M.ψ.symm y ∈ riemannianBallOf M.g₀ p r := by
        rw [M.ball_eq_preimage]
        simpa only [mem_preimage, Diffeomorph.apply_symm_apply] using hy
      have hbS := hb (M.ψ.symm y) hyS
      simpa only [hback, Diffeomorph.apply_symm_apply] using
        Naturality.Pullback.sectionalBoundedBelowAt_pullbackMetricCross M.g₀ M.ψ.symm y hbS
    exact le_iSup_of_le hbd le_rfl
  · refine iSup_le fun r => iSup_le fun hr => iSup_le fun hb => ?_
    apply le_iSup_of_le r
    apply le_iSup_of_le hr
    have hbd : ∀ y ∈ riemannianBallOf M.g₀ p r,
        Comparison.SectionalBoundedBelowAt M.g₀ y (-(r ^ 2)⁻¹) := by
      intro y hy
      rw [M.metric_eq]
      apply Naturality.Pullback.sectionalBoundedBelowAt_pullbackMetricCross g M.ψ y
      exact hb (M.ψ y) ((M.ball_eq_preimage p r).le hy)
    exact le_iSup_of_le hbd le_rfl

theorem curvatureDerivativeNorm_eq (k : ℕ) (p : M.W₀.Carrier) :
    curvatureDerivativeNorm M.g₀ k p = curvatureDerivativeNorm g k (M.ψ p) :=
  curvatureDerivativeNorm_of_injective_local_isometry M.g₀ g M.ψ M.ψ.isLocalDiffeomorph
    M.ψ.injective M.inner_eq k p

theorem preimage_boundary :
    M.ψ ⁻¹' W.model.boundary W.Carrier = M.W₀.model.boundary M.W₀.Carrier :=
  M.ψ.preimage_boundary (by simp)

theorem distanceToBoundary_eq (p : M.W₀.Carrier) :
    distanceToBoundary M.W₀ M.g₀ p = distanceToBoundary W g (M.ψ p) := by
  let e : M.W₀.model.boundary M.W₀.Carrier ≃ W.model.boundary W.Carrier :=
    M.ψ.toEquiv.subtypeEquiv fun x => by
      rw [← M.preimage_boundary]
      rfl
  unfold distanceToBoundary
  rw [← e.iInf_comp]
  exact iInf_congr fun q => M.edist_eq p q

variable {M} in
theorem volumeCollapsedAtCurvatureScale_iff {w : ℝ} {p : M.W₀.Carrier} :
    volumeCollapsedAtCurvatureScale M.g₀ w p ↔ volumeCollapsedAtCurvatureScale g w (M.ψ p) := by
  simp only [volumeCollapsedAtCurvatureScale, M.curvatureRadius_eq, M.ballVolume_eq]

variable {M} in
theorem boundaryVolumeCollapsed_iff {w : ℝ} :
    boundaryVolumeCollapsed M.W₀ M.g₀ w ↔ boundaryVolumeCollapsed W g w := by
  unfold boundaryVolumeCollapsed
  rw [M.ψ.surjective.forall]
  simp only [Diffeomorph.coe_toEquiv, M.distanceToBoundary_eq,
    volumeCollapsedAtCurvatureScale_iff]

variable {M} in
theorem curvatureDerivativesControlled_iff {k₀ : ℕ} {A : ℝ → ℝ} {w₀ : ℝ} :
    curvatureDerivativesControlled M.g₀ k₀ A w₀ ↔ curvatureDerivativesControlled g k₀ A w₀ := by
  unfold curvatureDerivativesControlled
  rw [M.ψ.surjective.forall]
  refine forall_congr' fun p => ?_
  simp only [Diffeomorph.coe_toEquiv, M.curvatureRadius_eq, M.ballVolume_eq,
    M.ball_eq_preimage, mem_preimage, M.curvatureDerivativeNorm_eq]
  constructor
  · intro h w r hw hw' hr hrad hvol k hk q hq
    simpa only [Diffeomorph.apply_symm_apply] using
      h w r hw hw' hr hrad hvol k hk (M.ψ.symm q) (by simpa only [Diffeomorph.apply_symm_apply])
  · intro h w r hw hw' hr hrad hvol k hk q hq
    exact h w r hw hw' hr hrad hvol k hk (M.ψ q) hq

theorem component_eq_preimage (i : Fin M.B₀.count) :
    M.B₀.component i = M.ψ ⁻¹' B.component (Fin.cast M.count_eq i) := by
  rw [← M.component_eq i]
  exact (preimage_image_eq _ M.ψ.injective).symm

theorem image_sublevel (F : M.W₀.Carrier → ℝ) (c : ℝ) :
    M.ψ '' {x | F x ≤ c} = {y | F (M.ψ.symm y) ≤ c} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_ofPred_eq, Diffeomorph.symm_apply_apply] using hx
  · intro hy
    exact ⟨M.ψ.symm y, hy, M.ψ.apply_symm_apply y⟩

end BoundaryModel

namespace BoundaryCuspModel

variable {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {B : NearlyCuspidalBoundary W g K δ} (M : BoundaryCuspModel W g B)

theorem collar_apply (i : Fin M.B₀.count) (q : CuspHalfSpace) :
    M.ψ ((M.B₀.collar i).toFun q) = (B.collar (Fin.cast M.count_eq i)).toFun q :=
  congrFun (M.collar_toFun i) q

theorem collar_toFun_eq (i : Fin M.B₀.count) :
    (M.B₀.collar i).toFun = M.ψ.symm ∘ (B.collar (Fin.cast M.count_eq i)).toFun := by
  funext q
  rw [Function.comp_apply, ← M.collar_apply i q, Diffeomorph.symm_apply_apply]

theorem image_collar_image (i : Fin M.B₀.count) (S : Set CuspHalfSpace) :
    M.ψ '' ((M.B₀.collar i).toFun '' S) = (B.collar (Fin.cast M.count_eq i)).toFun '' S := by
  rw [← image_comp, M.collar_toFun i]

theorem torusMetric_eq (i : Fin M.B₀.count) :
    (M.B₀.collar i).cusp.torusMetric = (B.collar (Fin.cast M.count_eq i)).cusp.torusMetric := by
  rw [M.collar_cusp i]

theorem invFunOn_collar_eq (i : Fin M.B₀.count) (x : M.W₀.Carrier) :
    Function.invFunOn (M.B₀.collar i).toFun cuspDomain x =
      Function.invFunOn (B.collar (Fin.cast M.count_eq i)).toFun cuspDomain (M.ψ x) := by
  have hpred : (fun a => a ∈ cuspDomain ∧ (M.B₀.collar i).toFun a = x) =
      (fun a => a ∈ cuspDomain ∧ (B.collar (Fin.cast M.count_eq i)).toFun a = M.ψ x) := by
    funext a
    rw [← M.collar_apply i a]
    exact propext (and_congr_right' ⟨fun h => by rw [h], fun h => M.ψ.injective h⟩)
  have key : ∀ (P Q : CuspHalfSpace → Prop), P = Q → ∀ (hP : ∃ a, P a) (hQ : ∃ a, Q a),
      Classical.choose hP = Classical.choose hQ := by
    intro P Q hPQ hP hQ
    subst hPQ
    rfl
  have hiff : (∃ a, a ∈ cuspDomain ∧ (M.B₀.collar i).toFun a = x) ↔
      ∃ a, a ∈ cuspDomain ∧ (B.collar (Fin.cast M.count_eq i)).toFun a = M.ψ x := by
    rw [hpred]
  unfold Function.invFunOn
  by_cases hc : ∃ a, a ∈ cuspDomain ∧ (M.B₀.collar i).toFun a = x
  · rw [dite_eq_left hc, dite_eq_left (hiff.mp hc)]
    exact key _ _ hpred hc (hiff.mp hc)
  · rw [dite_eq_right hc, dite_eq_right (mt hiff.mpr hc)]

end BoundaryCuspModel

theorem nonempty_boundaryModel (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) : Nonempty (BoundaryCuspModel W g B) := by
  let S : SmallManifoldModel (I := W.model) W.Carrier := smallManifoldModel
  have kS : CompactSpace S.Carrier := S.diffeo.toHomeomorph.symm.compactSpace
  obtain ⟨o₀, -⟩ := S.exists_orientation W.orientation
  let W₀ : CompactCarrier.{0} := { kind := W.kind, Carrier := S.Carrier, orientation := o₀ }
  let ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier := S.diffeo
  have cS : ConnectedSpace W₀.Carrier := (ψ.toHomeomorph.connectedSpace_iff).mpr inferInstance
  exact ⟨{
    W₀ := W₀
    connected₀ := cS
    ψ := ψ
    g₀ := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ
    metric_eq := rfl
    B₀ := B.pullback ψ
    count_eq := rfl
    component_eq := fun i => image_preimage_eq _ ψ.surjective
    collar_toFun := fun i => by
      funext q
      exact ψ.apply_symm_apply _
    collar_cusp := fun i => rfl }⟩

theorem exists_boundaryModels_standing (K : ℕ) (A : ℝ → ℝ) (δStar : ℝ)
    (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    (hs : ∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
      curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1))) :
    ∃ M : ∀ n, BoundaryCuspModel (W n) (g n) (B n),
      ∀ n, boundaryVolumeCollapsed (M n).W₀ (M n).g₀
          (boundaryCounterexampleRatio δStar (n + 1)) ∧
        curvatureDerivativesControlled (M n).g₀ K A (boundaryCounterexampleRatio δStar (n + 1)) :=
  ⟨fun n => (nonempty_boundaryModel (W n) (g n) (B n)).some, fun n =>
    ⟨BoundaryModel.boundaryVolumeCollapsed_iff.mpr (hs n).1,
      BoundaryModel.curvatureDerivativesControlled_iff.mpr (hs n).2⟩⟩

theorem exists_boundaryModels (K : ℕ) (A : ℝ → ℝ) (δStar : ℝ)
    (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    (hs : ∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
      curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1))) :
    ∃ M : ∀ n, BoundaryModel (W n) (g n) (B n),
      ∀ n, boundaryVolumeCollapsed (M n).W₀ (M n).g₀
          (boundaryCounterexampleRatio δStar (n + 1)) ∧
        curvatureDerivativesControlled (M n).g₀ K A
          (boundaryCounterexampleRatio δStar (n + 1)) := by
  obtain ⟨M, hM⟩ := exists_boundaryModels_standing K A δStar W g B hs
  exact ⟨fun n => (M n).toBoundaryModel, hM⟩

end DifferentialGeometry.Geometry.Collapse

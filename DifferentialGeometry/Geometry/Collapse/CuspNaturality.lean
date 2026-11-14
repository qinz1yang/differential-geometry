module

public import DifferentialGeometry.Geometry.Metric.Pullback.DerivativeNorm
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpace.Instances
public import DifferentialGeometry.Topology.Manifold.ImmersionInterior
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFinitePatch
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

def cuspInterior : Opens CuspHalfSpace :=
  ⟨{p | 0 < p.2.val 0 ∧ p.2.val 0 < 100},
    (isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp
      (continuous_subtype_val.comp continuous_snd))).inter
    (isOpen_lt ((EuclideanSpace.proj 0).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const)⟩

theorem cuspInterior_subset {p : CuspHalfSpace} (hp : p ∈ cuspInterior) :
    p ∈ cuspDomain := hp.2

instance sigmaCompact_halfSpace : SigmaCompactSpace (EuclideanHalfSpace 1) :=
  _root_.EuclideanHalfSpace.sigmaCompactSpace 1

instance sigmaCompact_cuspInterior : SigmaCompactSpace cuspInterior :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen halfCollarModel cuspInterior.isOpen)

section Interior

variable {W : CompactCarrier.{u}} {H : FiniteVolumeHyperbolicModel.{u}}
  (T : HyperbolicTruncation H) (i : Fin T.count)

theorem cuspMap_immersion (x : CuspHalfSpace) :
    Function.Injective (mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) x) :=
  ((T.cuspEmbedding i).isImmersion.isImmersionAt x).mfderiv_injective (by simp)

theorem finrank_cusp : Module.finrank ℝ
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  simp [Module.finrank_prod]

def cuspInteriorMap : cuspInterior → H.Carrier := fun x => T.cuspMap i x

theorem contMDiff_cuspInteriorMap :
    ContMDiff halfCollarModel (𝓡 3) ∞ (cuspInteriorMap T i) :=
  (T.cuspEmbedding i).contMDiff.comp
    (contMDiff_subtype_val (I := halfCollarModel) (U := cuspInterior))

theorem mfderiv_cuspInteriorMap (x : cuspInterior) (v : TangentSpace halfCollarModel x) :
    mfderiv halfCollarModel (𝓡 3) (cuspInteriorMap T i) x v =
      mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) (x : CuspHalfSpace) v :=
  DifferentialGeometry.RicciFlow.LongTime.mfderiv_comp_val (T.cuspMap i) cuspInterior (T.cuspEmbedding i).contMDiff.contMDiffOn x v

theorem cuspInteriorMap_immersion (x : cuspInterior) :
    Function.Injective (mfderiv halfCollarModel (𝓡 3) (cuspInteriorMap T i) x) := by
  intro v w h
  exact cuspMap_immersion T i x
    ((mfderiv_cuspInteriorMap T i x v).symm.trans (h.trans (mfderiv_cuspInteriorMap T i x w)))

theorem cuspInteriorMap_injective : Function.Injective (cuspInteriorMap T i) :=
  fun _ _ h => Subtype.ext ((T.cuspEmbedding i).isEmbedding.injective h)

theorem isLocalDiffeomorph_cuspInterior :
    IsLocalDiffeomorph halfCollarModel (𝓡 3) ∞ (cuspInteriorMap T i) := fun x =>
  isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv
    (contMDiff_cuspInteriorMap T i)
    ((halfCollarModel.isInteriorPoint_iff_isInteriorPoint_val).mpr (Geometry.Collapse.cusp_isInteriorPoint_of_height_pos x.2.1))
    (finrank_cusp) (cuspInteriorMap_immersion T i x)

def cuspInteriorDiffeo :
    cuspInterior ≃ₘ⟮halfCollarModel, 𝓡 3⟯ (isLocalDiffeomorph_cuspInterior T i).image :=
  diffeomorphOntoImage (cuspInteriorMap T i) (isLocalDiffeomorph_cuspInterior T i)
    (cuspInteriorMap_injective T i)

theorem mfderiv_cuspInteriorDiffeo (y : cuspInterior) (v : TangentSpace halfCollarModel y) :
    (mfderiv halfCollarModel (𝓡 3) (cuspInteriorDiffeo T i) y v :
        TangentSpace (𝓡 3) ((cuspInteriorDiffeo T i y : H.Carrier))) =
      mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) (y : CuspHalfSpace) v := by
  have hD : MDifferentiableAt halfCollarModel (𝓡 3) (cuspInteriorDiffeo T i) y :=
    ((cuspInteriorDiffeo T i).contMDiff).mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : (isLocalDiffeomorph_cuspInterior T i).image → H.Carrier)
      (cuspInteriorDiffeo T i y) :=
    (contMDiff_subtype_val (I := 𝓡 3)
      (U := (isLocalDiffeomorph_cuspInterior T i).image)).mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hcomp := mfderiv_comp (I := halfCollarModel) (I' := 𝓡 3) (I'' := 𝓡 3) y hval hD
  have hfun : ((Subtype.val : (isLocalDiffeomorph_cuspInterior T i).image → H.Carrier) ∘
      (cuspInteriorDiffeo T i)) = cuspInteriorMap T i := rfl
  rw [hfun] at hcomp
  refine Eq.trans ?_ (mfderiv_cuspInteriorMap T i y v)
  rw [hcomp]
  exact (DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 3)
    (isLocalDiffeomorph_cuspInterior T i).image (cuspInteriorDiffeo T i y)
    (mfderiv halfCollarModel (𝓡 3) (cuspInteriorDiffeo T i) y v)).symm

theorem interior_rawNorm_eq (g : SmoothRiemannianMetric W.model W.Carrier)
    (f : H.Carrier → W.Carrier) (Uo : Opens H.Carrier)
    (hrange : ∀ p ∈ cuspDomain, T.cuspMap i p ∈ Uo)
    (hf : ContMDiffOn (𝓡 3) W.model ∞ f Uo)
    (himm : ∀ y ∈ Uo, Function.Injective (mfderiv (𝓡 3) W.model f y)) (k : ℕ)
    (x : cuspInterior) :
    tensor0SFiberNorm (T.cusp i).metric (x : CuspHalfSpace) (2 + k)
        (iteratedMetricCovariantDerivative (T.cusp i).metric 2
          (DifferentialGeometry.RicciFlow.LongTime.rawPullbackError g (T.cusp i).metric (f ∘ T.cuspMap i)) k (x : CuspHalfSpace)) =
      tensor0SFiberNorm H.metric (T.cuspMap i x) (2 + k)
        (iteratedMetricCovariantDerivative H.metric 2
          (DifferentialGeometry.RicciFlow.LongTime.rawPullbackError g H.metric f) k (T.cuspMap i x)) := by
  classical
  let D := cuspInteriorDiffeo T i
  let hl := isLocalDiffeomorph_cuspInterior T i
  let V := hl.image
  have hVU : (V : Set H.Carrier) ⊆ Uo := by
    have hco : (V : Set H.Carrier) = Set.range (cuspInteriorMap T i) := hl.image_coe
    rw [hco]
    rintro _ ⟨y, rfl⟩
    exact hrange _ (cuspInterior_subset y.2)
  have hfe : ContMDiffOn halfCollarModel W.model ∞ (f ∘ T.cuspMap i) cuspInterior :=
    hf.comp (T.cuspEmbedding i).contMDiff.contMDiffOn
      (fun y hy => hrange y (cuspInterior_subset hy))
  have himme : ∀ y ∈ (cuspInterior : Set CuspHalfSpace),
      Function.Injective (mfderiv halfCollarModel W.model (f ∘ T.cuspMap i) y) := by
    intro y hy v w h
    have hyU : T.cuspMap i y ∈ Uo := hrange y (cuspInterior_subset hy)
    have hfd : MDifferentiableAt (𝓡 3) W.model f (T.cuspMap i y) :=
      (hf.contMDiffAt (Uo.isOpen.mem_nhds hyU)).mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    have hφd : MDifferentiableAt halfCollarModel (𝓡 3) (T.cuspMap i) y :=
      (T.cuspEmbedding i).contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    rw [mfderiv_comp y hfd hφd] at h
    exact cuspMap_immersion T i y (himm _ hyU h)
  rw [DifferentialGeometry.RicciFlow.LongTime.rawNorm_eq_metricDerivNorm g (T.cusp i).metric (f ∘ T.cuspMap i) cuspInterior hfe
    himme k x]
  have hfV : ContMDiffOn (𝓡 3) W.model ∞ f V := hf.mono hVU
  have himmV : ∀ y ∈ (V : Set H.Carrier), Function.Injective (mfderiv (𝓡 3) W.model f y) :=
    fun y hy => himm y (hVU hy)
  have hH := DifferentialGeometry.RicciFlow.LongTime.rawNorm_eq_metricDerivNorm g H.metric f V hfV himmV k (D x)
  have hpt : T.cuspMap i x = ((D x : V) : H.Carrier) := rfl
  rw [hpt, hH]
  have : IsManifold halfCollarModel 1 cuspInterior := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold halfCollarModel 2 cuspInterior := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold halfCollarModel ((∞ : WithTop ℕ∞) + 1) cuspInterior := by
    simpa using (inferInstance : IsManifold halfCollarModel ∞ cuspInterior)
  have : IsManifold (𝓡 3) 1 V := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold (𝓡 3) 2 V := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold (𝓡 3) ((∞ : WithTop ℕ∞) + 1) V := by
    simpa using (inferInstance : IsManifold (𝓡 3) ∞ V)
  have main : ∀ (qe : SmoothRiemannianMetric halfCollarModel cuspInterior)
      (qv : SmoothRiemannianMetric (𝓡 3) V)
      (hP : SmoothRiemannianMetric halfCollarModel cuspInterior)
      (hV : SmoothRiemannianMetric (𝓡 3) V),
      (∀ y v w, qe.inner y v w = qv.inner (D y) (mfderiv halfCollarModel (𝓡 3) D y v)
        (mfderiv halfCollarModel (𝓡 3) D y w)) →
      (∀ y v w, hP.inner y v w = hV.inner (D y) (mfderiv halfCollarModel (𝓡 3) D y v)
        (mfderiv halfCollarModel (𝓡 3) D y w)) →
      metricDerivNorm k qe hP hP x = metricDerivNorm k qv hV hV (D x) := by
    intro qe qv hP hV h1 h2
    have e1 : qe = Diffeomorph.pullbackMetricCross qv D :=
      SmoothRiemannianMetric.ext_inner (fun y v w =>
        (h1 y v w).trans (Diffeomorph.pullbackMetricCross_inner qv D y v w).symm)
    have e2 : hP = Diffeomorph.pullbackMetricCross hV D :=
      SmoothRiemannianMetric.ext_inner (fun y v w =>
        (h2 y v w).trans (Diffeomorph.pullbackMetricCross_inner hV D y v w).symm)
    rw [e1, e2]
    exact metricDerivNorm_pullbackCross qv hV hV D k x
  refine main _ _ _ _ ?_ ?_
  · intro y v w
    have hF2 : ContMDiff (𝓡 3) W.model ∞ (fun z : V => f z) := DifferentialGeometry.RicciFlow.LongTime.contMDiff_restrict f V hfV
    have hDd : MDifferentiableAt halfCollarModel (𝓡 3) D y := D.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    have hc : mfderiv halfCollarModel W.model (fun z : cuspInterior => (f ∘ T.cuspMap i) z) y =
        (mfderiv (𝓡 3) W.model (fun z : V => f z) (D y)).comp
          (mfderiv halfCollarModel (𝓡 3) D y) :=
      mfderiv_comp y (hF2.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)) hDd
    change localPullInner (I := halfCollarModel) (J := W.model) g
        (fun z : cuspInterior => (f ∘ T.cuspMap i) z) y v w =
      localPullInner (I := 𝓡 3) (J := W.model) g (fun z : V => f z) (D y)
        (mfderiv halfCollarModel (𝓡 3) D y v) (mfderiv halfCollarModel (𝓡 3) D y w)
    rw [localPullInner_apply, localPullInner_apply, hc]
    rfl
  · intro y v w
    change (T.cusp i).metric.inner (y : CuspHalfSpace) v w = H.metric.inner (D y : H.Carrier)
      (mfderiv halfCollarModel (𝓡 3) D y v) (mfderiv halfCollarModel (𝓡 3) D y w)
    rw [mfderiv_cuspInteriorDiffeo T i y v, mfderiv_cuspInteriorDiffeo T i y w]
    exact (T.cuspIsometry i (y : CuspHalfSpace) v w).symm

end Interior

end DifferentialGeometry.Geometry.Collapse

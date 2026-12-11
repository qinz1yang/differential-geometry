module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryOpenGeodesic
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.SmoothSpray
public import DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Analysis.Calculus.ContDiff.AnisotropicJoint
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Speed
public import DifferentialGeometry.Analysis.ODE.IndexForm.ConjugatePoint

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Geodesic.Equation

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

noncomputable def boundaryInteriorAtlasMetric (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    SmoothRiemannianMetric 𝓘(ℝ, E) U :=
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.restrictOpen U) Φ.symm

theorem boundaryInteriorAtlasMetric_inner (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    ∀ x : U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
      (boundaryInteriorAtlasMetric g).inner x v w = g.inner (x : M)
        (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x v)
        (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x w) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  intro x v w
  have hΦ := (Φ.symm.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt I I (Subtype.val : U → M) (Φ.symm x) :=
    (DifferentialGeometry.hasMFDerivAt_subtype_val (I := I) U (Φ.symm x)).mdifferentiableAt
  have hcomp := mfderiv_comp x hval hΦ
  have hfun : (Subtype.val : U → M) ∘ (Φ.symm : U → U) = Subtype.val := by
    funext z
    rfl
  rw [hfun] at hcomp
  rw [DifferentialGeometry.mfderiv_subtype_val (I := I) U (Φ.symm x)] at hcomp
  have hcompV := congrArg (fun B : TangentSpace 𝓘(ℝ, E) x →L[ℝ]
    TangentSpace I (x : M) => B v) hcomp
  have hcompW := congrArg (fun B : TangentSpace 𝓘(ℝ, E) x →L[ℝ]
    TangentSpace I (x : M) => B w) hcomp
  change mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x v =
    mfderiv 𝓘(ℝ, E) I Φ.symm x v at hcompV
  change mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x w =
    mfderiv 𝓘(ℝ, E) I Φ.symm x w at hcompW
  have hpull := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (g.restrictOpen U) Φ.symm x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner] at hpull
  change (boundaryInteriorAtlasMetric g).inner x v w = _ at hpull
  exact hpull.trans (by
    change g.inner (x : M) (mfderiv 𝓘(ℝ, E) I Φ.symm x v)
      (mfderiv 𝓘(ℝ, E) I Φ.symm x w) = _
    rw [← hcompV, ← hcompW])

theorem boundaryInteriorAtlas_geodesicEquation (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    ∀ (γ : ℝ → U) (t : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ t →
      HasGeodesicEquationAt (boundaryInteriorAtlasMetric g) γ t →
      HasGeodesicEquationAt g (fun s => (γ s : M)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  intro γ t hγ hgeo
  have hmapped := Geodesic.Naturality.geoEq_mapCrossAt (g.restrictOpen U) Φ.symm γ t hγ hgeo
  change HasGeodesicEquationAt (g.restrictOpen U) γ t at hmapped
  exact (boundaryOpen_geodesicEquation_iff (g := g) (U := U)
    (γ := γ) (t := t) (γ t).property).mp hmapped

theorem boundaryInteriorAtlas_geodesicFlow (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    IsOpen k.geodesicFlowDomain ∧
      ContMDiffOn ((𝓘(ℝ, E)).tangent.prod 𝓘(ℝ)) I ∞
        (fun q => ((k.geodesicFlow q.1 q.2).proj : M)) k.geodesicFlowDomain ∧
      ∀ (seed : TangentBundle 𝓘(ℝ, E) U) (t : ℝ), (seed, t) ∈ k.geodesicFlowDomain →
        HasGeodesicEquationAt g (fun s => ((k.geodesicFlow seed s).proj : M)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  have hdomain : IsOpen k.geodesicFlowDomain := k.isOpen_geodesicFlowDomain (r := ⊤) le_top
  have hflow := k.contMDiffOn_geodesicFlow (r := ⊤) le_top
  have hproj : ContMDiff (𝓘(ℝ, E)).tangent 𝓘(ℝ, E)
      ∞ (TotalSpace.proj : TangentBundle 𝓘(ℝ, E) U → U) :=
    contMDiff_proj (TangentSpace 𝓘(ℝ, E) : U → Type _)
  have hval := DifferentialGeometry.Manifold.contMDiff_intrinsicInterior_val
    I ∞ (by simp) (M := M)
  have hmap : ContMDiffOn ((𝓘(ℝ, E)).tangent.prod 𝓘(ℝ)) I ∞
      (fun q => ((k.geodesicFlow q.1 q.2).proj : M)) k.geodesicFlowDomain :=
    hval.comp_contMDiffOn (hproj.comp_contMDiffOn hflow)
  refine ⟨hdomain, hmap, ?_⟩
  intro seed t ht
  obtain ⟨p, v⟩ := seed
  have hnew : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞
      (fun s => (k.geodesicFlow (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) U) s).proj) t := by
    have hphase := hflow.contMDiffAt (hdomain.mem_nhds ht)
    exact hproj.contMDiffAt.comp t
      (hphase.comp t (contMDiff_const.prodMk contMDiff_id).contMDiffAt)
  have hinitial := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow k p v
  have hgeo := (hinitial.isGeodesicAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds ht)).hasGeodesicEquationAt
  exact boundaryInteriorAtlas_geodesicEquation g _ t hnew hgeo

end DifferentialGeometry.Geometry.Comparison.Volume

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryInteriorFlow_original_velocity (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ (seed : TangentBundle 𝓘(ℝ, E) U) (t : ℝ), (seed, t) ∈ k.geodesicFlowDomain →
      (mfderiv 𝓘(ℝ) I (fun s => ((k.geodesicFlow seed s).proj : M)) t (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) (k.geodesicFlow seed t).proj
          (k.geodesicFlow seed t).snd := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro seed t ht
  have hval := DifferentialGeometry.Manifold.contMDiff_intrinsicInterior_val
    I ∞ (by simp) (M := M)
  have hnative := k.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top ht
  have hcomp := mfderiv_comp t
    ((hval.contMDiffAt (x := (k.geodesicFlow seed t).proj)).mdifferentiableAt (by simp))
    hnative.mdifferentiableAt
  have hvelocity := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hnative.mfderiv
  have hvelocityApplied :
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => (k.geodesicFlow seed s).proj) t (1 : ℝ) : E) =
        (k.geodesicFlow seed t).snd := by
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ, E)
      (fun s => (k.geodesicFlow seed s).proj) t (1 : ℝ) : E) =
        (1 : ℝ) • (k.geodesicFlow seed t).snd at hvelocity
    simpa only [one_smul] using hvelocity
  have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hcomp
  change (mfderiv 𝓘(ℝ) I (fun s => ((k.geodesicFlow seed s).proj : M)) t (1 : ℝ) : E) =
    mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) (k.geodesicFlow seed t).proj
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => (k.geodesicFlow seed s).proj) t (1 : ℝ)) at happ
  exact happ.trans (congrArg
    (fun v : E => mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M)
      (k.geodesicFlow seed t).proj v) hvelocityApplied)

theorem boundaryInteriorFlow_original_speed (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ (seed : TangentBundle 𝓘(ℝ, E) U) (t : ℝ), (seed, t) ∈ k.geodesicFlowDomain →
      g.inner ((k.geodesicFlow seed t).proj : M)
        (mfderiv 𝓘(ℝ) I (fun s => ((k.geodesicFlow seed s).proj : M)) t (1 : ℝ))
        (mfderiv 𝓘(ℝ) I (fun s => ((k.geodesicFlow seed s).proj : M)) t (1 : ℝ)) =
      g.inner (seed.proj : M)
        (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) seed.proj seed.snd)
        (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) seed.proj seed.snd) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro seed t ht
  have hvel := boundaryInteriorFlow_original_velocity g seed t ht
  have htime := boundaryInteriorAtlasMetric_inner g (k.geodesicFlow seed t).proj
    (k.geodesicFlow seed t).snd (k.geodesicFlow seed t).snd
  have hinitial := boundaryInteriorAtlasMetric_inner g seed.proj seed.snd seed.snd
  have hconserve := k.inner_geodesicFlow_eq (r := ⊤) le_top seed t ht
  have hv : (mfderiv 𝓘(ℝ) I (fun s => ((k.geodesicFlow seed s).proj : M)) t (1 : ℝ)) =
      mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) (k.geodesicFlow seed t).proj
        (k.geodesicFlow seed t).snd := hvel
  rw [hv]
  exact htime.symm.trans (hconserve.trans hinitial)

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Geometry.Comparison.Volume

private theorem general_indexForm_nonneg_of_perpFrame_indexForm_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {J : ModelWithCorners ℝ E E} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold J ∞ N] [T2Space N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric J N) (γ : ℝ → N)
    (F : ι → ∀ t : ℝ, TangentSpace J (γ t))
    (R : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hFdiff : ∀ i t, 0 < t →
      DifferentiableAt ℝ (chartRepAt (I := J) γ (F i) t) t)
    (hFpar : ∀ i t, 0 < t →
      covDerivAlong (I := J) g γ (F i) t = 0)
    (hFON : ∀ t, 0 < t → ∀ i j,
      g.inner (γ t) (F i t) (F j t) = if i = j then 1 else 0)
    (hRmatch : ∀ t, 0 < t →
      R t = perpCurvOp (I := J) g γ F t)
    (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (Z : ℝ → EuclideanSpace ℝ ι) (hZ : ContDiff ℝ ∞ Z)
    (hframe : 0 ≤ Variation.SecondVariation.indexForm (I := J) g γ a 1
      (perpFrameLift (I := J) F Z) (perpFrameLift (I := J) F Z)) :
    0 ≤ DifferentialGeometry.Analysis.ODE.indexForm R a 1
      Z (deriv Z) Z (deriv Z) := by
  have ha1 : a < 1 := ha.2
  have hframeIndex := perpLift_indexForm (I := J) g γ F Z Z a 1
    (fun t _ => (hZ.differentiable (by simp)).differentiableAt)
    (fun t _ => (hZ.differentiable (by simp)).differentiableAt)
    (fun i t ht => by
      have ht' : t ∈ Icc a 1 := by rwa [uIcc_of_le ha1.le] at ht
      exact hFdiff i t (lt_of_lt_of_le ha.1 ht'.1))
    (fun i t ht => by
      have ht' : t ∈ Icc a 1 := by rwa [uIcc_of_le ha1.le] at ht
      exact hFpar i t (lt_of_lt_of_le ha.1 ht'.1))
    (fun t ht i j => by
      have ht' : t ∈ Icc a 1 := by rwa [uIcc_of_le ha1.le] at ht
      exact hFON t (lt_of_lt_of_le ha.1 ht'.1) i j)
  have hrewrite :
      DifferentialGeometry.Analysis.ODE.indexForm R a 1 Z (deriv Z) Z (deriv Z) =
        DifferentialGeometry.Analysis.ODE.indexForm
          (perpCurvOp (I := J) g γ F) a 1 Z (deriv Z) Z (deriv Z) := by
    unfold DifferentialGeometry.Analysis.ODE.indexForm
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a 1 := by rwa [uIcc_of_le ha1.le] at hs
    unfold DifferentialGeometry.Analysis.ODE.indexIntegrand
    rw [hRmatch s (lt_of_lt_of_le ha.1 hs'.1)]
  rw [hrewrite]
  rw [← hframeIndex]
  exact hframe

theorem boundaryOriginal_actualSegment_index_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {J : ModelWithCorners ℝ E E} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold J ∞ N] [T2Space N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric J N) (Γ : ℝ → N) (L : ℝ)
    (hL : 0 ≤ L) (hΓ : ContMDiff 𝓘(ℝ, ℝ) J ∞ Γ)
    (hgeo : IsGeodesicOn (I := J) g Γ (Icc 0 L))
    (hmin : ∀ η : ℝ → N, ContMDiffOn 𝓘(ℝ) J 1 η (Icc 0 L) →
      η 0 = Γ 0 → η L = Γ L →
      Variation.Curve.arcLength (I := J) g Γ 0 L ≤ Variation.Curve.arcLength (I := J) g η 0 L)
    (hUnit : ∀ t ∈ Icc (0 : ℝ) L,
      g.inner (Γ t) (mfderiv 𝓘(ℝ) J Γ t 1) (mfderiv 𝓘(ℝ) J Γ t 1) = 1)
    (F : ι → ∀ t : ℝ, TangentSpace J (Γ t))
    (hFbundle : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J.tangent ∞
      (fun t => TotalSpace.mk' E (Γ t) (F i t)))
    (hFdiff : ∀ i t, t ∈ Icc (0 : ℝ) L →
      DifferentiableAt ℝ (chartRepAt (I := J) Γ (F i) t) t)
    (hFpar : ∀ i t, t ∈ Icc (0 : ℝ) L →
      covDerivAlong (I := J) g Γ (F i) t = 0)
    (hFON : ∀ t, t ∈ Icc (0 : ℝ) L → ∀ i j,
      g.inner (Γ t) (F i t) (F j t) = if i = j then 1 else 0)
    (hFperp : ∀ t, t ∈ Icc (0 : ℝ) L → ∀ i,
      g.inner (Γ t) (F i t) (mfderiv 𝓘(ℝ) J Γ t 1) = 0)
    (Z : ℝ → EuclideanSpace ℝ ι) (hZ : ContDiff ℝ ∞ Z)
    (hZ0 : Z 0 = 0) (hZL : Z L = 0) :
    0 ≤ DifferentialGeometry.Analysis.ODE.indexForm
      (perpCurvOp (I := J) g Γ F) 0 L Z (deriv Z) Z (deriv Z) := by
  let V : ∀ t : ℝ, TangentSpace J (Γ t) :=
    fun t => perpFrameLift (I := J) F Z t
  have hVbundle : ContMDiff 𝓘(ℝ, ℝ) J.tangent (8 : ℕ)
      (fun t => TotalSpace.mk' E (Γ t) (V t)) :=
    (perpLift_smooth (I := J) hΓ F Z hZ hFbundle).of_le
      (WithTop.coe_le_coe.mpr (le_top : (8 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hVperp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      g.inner (Γ t) (V t) (mfderiv 𝓘(ℝ) J Γ t 1) = 0 :=
    perpLift_perp (I := J) g F Z t (mfderiv 𝓘(ℝ) J Γ t 1)
      (fun i => hFperp t ht i)
  have hgeomIndex := Variation.SecondVariation.indexForm_nonneg_of_minimising_geodesic (I := J) g Γ L V hL
    hVbundle hgeo hmin hUnit hVperp
      (perpLift_zero (I := J) F Z 0 hZ0)
      (perpLift_zero (I := J) F Z L hZL)
  have hindexEq : Variation.SecondVariation.indexForm (I := J) g Γ 0 L V V =
      DifferentialGeometry.Analysis.ODE.indexForm
        (perpCurvOp (I := J) g Γ F) 0 L Z (deriv Z) Z (deriv Z) := by
    exact perpLift_indexForm (I := J) g Γ F Z Z 0 L
      (fun t _ => (hZ.differentiable (by simp)).differentiableAt)
      (fun t _ => (hZ.differentiable (by simp)).differentiableAt)
      (fun i t ht => hFdiff i t (by simpa only [uIcc_of_le hL] using ht))
      (fun i t ht => hFpar i t (by simpa only [uIcc_of_le hL] using ht))
      (fun t ht i j => hFON t (by simpa only [uIcc_of_le hL] using ht) i j)
  rw [← hindexEq]
  exact hgeomIndex

theorem boundaryOriginal_shifted_index_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {J : ModelWithCorners ℝ E E} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold J ∞ N] [T2Space N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric J N) (Γ : ℝ → N)
    (R : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (F : ι → ∀ t : ℝ, TangentSpace J (Γ t)) (a : ℝ)
    (ha : a ∈ Ioo (0 : ℝ) 1)
    (hΓ : ContMDiff 𝓘(ℝ, ℝ) J ∞ Γ)
    (hgeo : IsGeodesicOn (I := J) g Γ (Icc 0 (1 - a)))
    (hmin : ∀ η : ℝ → N, ContMDiffOn 𝓘(ℝ) J 1 η (Icc 0 (1 - a)) →
      η 0 = Γ 0 → η (1 - a) = Γ (1 - a) →
      Variation.Curve.arcLength (I := J) g Γ 0 (1 - a) ≤ Variation.Curve.arcLength (I := J) g η 0 (1 - a))
    (hUnit : ∀ t ∈ Icc (0 : ℝ) (1 - a),
      g.inner (Γ t) (mfderiv 𝓘(ℝ) J Γ t 1) (mfderiv 𝓘(ℝ) J Γ t 1) = 1)
    (hFbundle : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J.tangent ∞
      (fun t => TotalSpace.mk' E (Γ t) (F i t)))
    (hFdiff : ∀ i t, t ∈ Icc (0 : ℝ) (1 - a) →
      DifferentiableAt ℝ (chartRepAt (I := J) Γ (F i) t) t)
    (hFpar : ∀ i t, t ∈ Icc (0 : ℝ) (1 - a) →
      covDerivAlong (I := J) g Γ (F i) t = 0)
    (hFON : ∀ t, t ∈ Icc (0 : ℝ) (1 - a) → ∀ i j,
      g.inner (Γ t) (F i t) (F j t) = if i = j then 1 else 0)
    (hFperp : ∀ t, t ∈ Icc (0 : ℝ) (1 - a) → ∀ i,
      g.inner (Γ t) (F i t) (mfderiv 𝓘(ℝ) J Γ t 1) = 0)
    (hRmatch : ∀ t, t ∈ Icc (0 : ℝ) (1 - a) →
      perpCurvOp (I := J) g Γ F t = R (a + t))
    (Z : ℝ → EuclideanSpace ℝ ι) (hZ : ContDiff ℝ ∞ Z)
    (hZa : Z a = 0) (hZ1 : Z 1 = 0) :
    0 ≤ DifferentialGeometry.Analysis.ODE.indexForm R a 1 Z (deriv Z) Z (deriv Z) := by
  let W : ℝ → EuclideanSpace ℝ ι := fun t => Z (a + t)
  have hW : ContDiff ℝ ∞ W := by
    exact hZ.comp (contDiff_const.add contDiff_id)
  have hW0 : W 0 = 0 := by simpa [W] using hZa
  have hWL : W (1 - a) = 0 := by
    change Z (a + (1 - a)) = 0
    rw [show a + (1 - a) = 1 by ring, hZ1]
  have hcurveIndex := boundaryOriginal_actualSegment_index_nonneg g Γ (1 - a)
    (sub_nonneg.mpr ha.2.le) hΓ hgeo hmin hUnit F hFbundle hFdiff hFpar hFON hFperp
    W hW hW0 hWL
  have hderiv (t : ℝ) : deriv W t = deriv Z (a + t) := by
    have h := deriv_affine_comp hZ a 1 t
    simpa only [W, one_smul, one_mul] using h
  have hframeCurveIndex :
      DifferentialGeometry.Analysis.ODE.indexForm
        (perpCurvOp (I := J) g Γ F) 0 (1 - a) W (deriv W) W (deriv W) =
      DifferentialGeometry.Analysis.ODE.indexForm
        (fun t => R (a + t)) 0 (1 - a) W (fun t => deriv Z (a + t))
          W (fun t => deriv Z (a + t)) := by
    unfold DifferentialGeometry.Analysis.ODE.indexForm
    have hderivEq : deriv W = fun t => deriv Z (a + t) := funext hderiv
    rw [hderivEq]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) (1 - a) := by
      rwa [uIcc_of_le (sub_nonneg.mpr ha.2.le)] at ht
    simp only [DifferentialGeometry.Analysis.ODE.indexIntegrand]
    rw [hRmatch t ht']
  have htranslate := indexForm_affine_comp
    (a := a) (ℓ := 1) (s := 0) (t := 1 - a) (R := R) (W := Z) (V := deriv Z)
  have htranslate' :
      DifferentialGeometry.Analysis.ODE.indexForm
        (fun t => R (a + t)) 0 (1 - a) W (fun t => deriv Z (a + t))
          W (fun t => deriv Z (a + t)) =
        DifferentialGeometry.Analysis.ODE.indexForm R a 1 Z (deriv Z) Z (deriv Z) := by
    simpa [W, one_pow, one_smul, zero_add, one_mul, sub_add_cancel] using htranslate
  calc
    0 ≤ DifferentialGeometry.Analysis.ODE.indexForm
        (perpCurvOp (I := J) g Γ F) 0 (1 - a) W (deriv W) W (deriv W) :=
      hcurveIndex
    _ = DifferentialGeometry.Analysis.ODE.indexForm
        (fun t => R (a + t)) 0 (1 - a) W (fun t => deriv Z (a + t))
          W (fun t => deriv Z (a + t)) := hframeCurveIndex
    _ = DifferentialGeometry.Analysis.ODE.indexForm R a 1 Z (deriv Z) Z (deriv Z) :=
      htranslate'

theorem boundaryOriginal_alive_noConj_of_index
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {J : ModelWithCorners ℝ E E} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold J ∞ N] [T2Space N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric J N) (γ : ℝ → N)
    (F : ι → ∀ t : ℝ, TangentSpace J (γ t))
    (R : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {y v : ℝ → EuclideanSpace ℝ ι} (c : ℝ)
    (hFdiff : ∀ i t, 0 < t →
      DifferentiableAt ℝ (chartRepAt (I := J) γ (F i) t) t)
    (hFpar : ∀ i t, 0 < t →
      covDerivAlong (I := J) g γ (F i) t = 0)
    (hFON : ∀ t, 0 < t → ∀ i j,
      g.inner (γ t) (F i t) (F j t) = if i = j then 1 else 0)
    (hRmatch : ∀ t, 0 < t →
      R t = perpCurvOp (I := J) g γ F t)
    (hRcont : ContinuousOn R (Icc (0 : ℝ) 1))
    (hRsym : ∀ s, ∀ x x' : EuclideanSpace ℝ ι,
      ⟪R s x, x'⟫ = ⟪x, R s x'⟫)
    (hsol : IsJacobiFieldOn R 0 1 y v)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hy : ContDiff ℝ ∞ y) (hya : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0)
    (hactualIndex : ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 →
      ∀ Z : ℝ → EuclideanSpace ℝ ι, ContDiff ℝ ∞ Z → Z a = 0 → Z 1 = 0 →
      0 ≤ Variation.SecondVariation.indexForm (I := J) g γ a 1
        (perpFrameLift (I := J) F Z)
        (perpFrameLift (I := J) F Z)) : False := by
  have hnonneg : ∀ a ∈ Ioo (0 : ℝ) 1,
      ∀ Z : ℝ → EuclideanSpace ℝ ι, ContDiff ℝ ∞ Z → Z a = 0 → Z 1 = 0 →
        0 ≤ DifferentialGeometry.Analysis.ODE.indexForm R a 1
          Z (deriv Z) Z (deriv Z) := by
    intro a ha Z hZ hZa hZ1
    exact general_indexForm_nonneg_of_perpFrame_indexForm_nonneg
      g γ F R hFdiff hFpar hFON hRmatch a ha Z hZ
      (hactualIndex a ha Z hZ hZa hZ1)
  exact DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn.not_conjugate_of_indexForm_nonneg_shifted
    hsol hRcont hRsym hy hya hne hnonneg c hc hyc

theorem boundaryOriginal_alive_noConj_of_shifted_minimizers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {J : ModelWithCorners ℝ E E} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold J ∞ N] [T2Space N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric J N) (γ : ℝ → N)
    (R : ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {y v : ℝ → EuclideanSpace ℝ ι} (c : ℝ)
    (hRcont : ContinuousOn R (Icc (0 : ℝ) 1))
    (hRsym : ∀ s, ∀ x x' : EuclideanSpace ℝ ι,
      ⟪R s x, x'⟫ = ⟪x, R s x'⟫)
    (hsol : IsJacobiFieldOn R 0 1 y v)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hy : ContDiff ℝ ∞ y) (hya : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0)
    (hminSegments : ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 →
      ∃ Γ : ℝ → N,
        ContMDiff 𝓘(ℝ, ℝ) J ∞ Γ ∧
        (∀ t ∈ Icc (0 : ℝ) (1 - a), Γ t = γ (a + t)) ∧
        IsGeodesicOn (I := J) g Γ (Icc 0 (1 - a)) ∧
        (∀ η : ℝ → N, ContMDiffOn 𝓘(ℝ) J 1 η (Icc 0 (1 - a)) →
          η 0 = Γ 0 → η (1 - a) = Γ (1 - a) →
          Variation.Curve.arcLength (I := J) g Γ 0 (1 - a) ≤ Variation.Curve.arcLength (I := J) g η 0 (1 - a)) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 - a),
          g.inner (Γ t) (mfderiv 𝓘(ℝ) J Γ t 1)
            (mfderiv 𝓘(ℝ) J Γ t 1) = 1) ∧
        ∃ F' : ι → ∀ t : ℝ, TangentSpace J (Γ t),
          (∀ i, ContMDiff 𝓘(ℝ, ℝ) J.tangent ∞
            (fun t => TotalSpace.mk' E (Γ t) (F' i t))) ∧
          (∀ i t, t ∈ Icc (0 : ℝ) (1 - a) →
            DifferentiableAt ℝ (chartRepAt (I := J) Γ (F' i) t) t) ∧
          (∀ i t, t ∈ Icc (0 : ℝ) (1 - a) →
            covDerivAlong (I := J) g Γ (F' i) t = 0) ∧
          (∀ t, t ∈ Icc (0 : ℝ) (1 - a) → ∀ i j,
            g.inner (Γ t) (F' i t) (F' j t) = if i = j then 1 else 0) ∧
          (∀ t, t ∈ Icc (0 : ℝ) (1 - a) → ∀ i,
            g.inner (Γ t) (F' i t) (mfderiv 𝓘(ℝ) J Γ t 1) = 0) ∧
          (∀ t, t ∈ Icc (0 : ℝ) (1 - a) →
            perpCurvOp (I := J) g Γ F' t = R (a + t))) : False := by
  have hnonneg : ∀ a ∈ Ioo (0 : ℝ) 1,
      ∀ Z : ℝ → EuclideanSpace ℝ ι, ContDiff ℝ ∞ Z → Z a = 0 → Z 1 = 0 →
        0 ≤ DifferentialGeometry.Analysis.ODE.indexForm R a 1
          Z (deriv Z) Z (deriv Z) := by
    intro a ha Z hZ hZa hZ1
    obtain ⟨Γ, hΓ, _hΓeq, hgeo, hmin, hUnit, F', hFbundle', hFdiff', hFpar',
      hFON', hFperp', hRmatch'⟩ := hminSegments a ha
    exact boundaryOriginal_shifted_index_nonneg
      g Γ R F' a ha hΓ hgeo hmin hUnit hFbundle' hFdiff' hFpar' hFON' hFperp'
      hRmatch' Z hZ hZa hZ1
  exact DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn.not_conjugate_of_indexForm_nonneg_shifted
    hsol hRcont hRsym hy hya hne hnonneg c hc hyc

theorem boundaryOriginal_cornerPole_noConj_of_index
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (p : M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let : ChartedSpace E U :=
      DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let : IsManifold 𝓘(ℝ, E) ∞ U :=
      DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    I.IsBoundaryPoint p →
    ∀ (γ : ℝ → U)
      (F : Fin 2 → ∀ t, TangentSpace (𝓘(ℝ, E)) (γ t))
      (R : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      {y v : ℝ → EuclideanSpace ℝ (Fin 2)} (c : ℝ),
      Tendsto (fun t : ℝ => ((γ t : U) : M)) (𝓝[>] (0 : ℝ)) (𝓝 p) →
      (∀ i t, 0 < t → DifferentiableAt ℝ
        (chartRepAt (I := 𝓘(ℝ, E)) γ (F i) t) t) →
      (∀ i t, 0 < t → covDerivAlong (I := 𝓘(ℝ, E)) k γ (F i) t = 0) →
      (∀ t, 0 < t → ∀ i j,
        k.inner (γ t) (F i t) (F j t) = if i = j then 1 else 0) →
      (∀ t, 0 < t → ∀ i,
        k.inner (γ t) (F i t) (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E)) γ t) = 0) →
      (∀ t, 0 < t → R t = perpCurvOp (I := 𝓘(ℝ, E)) k γ F t) →
      ContinuousOn R (Icc (0 : ℝ) 1) →
      (∀ s, ∀ x x' : EuclideanSpace ℝ (Fin 2),
        ⟪R s x, x'⟫ = ⟪x, R s x'⟫) →
      IsJacobiFieldOn R 0 1 y v → c ∈ Ioo (0 : ℝ) 1 →
      ContDiff ℝ ∞ y → y 0 = 0 → y c = 0 →
      (∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) →
      (∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 →
        ∀ Z : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ Z →
          Z a = 0 → Z 1 = 0 →
          0 ≤ Variation.SecondVariation.indexForm (I := 𝓘(ℝ, E)) k γ a 1
            (perpFrameLift (I := 𝓘(ℝ, E)) F Z)
            (perpFrameLift (I := 𝓘(ℝ, E)) F Z)) → False := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let : ChartedSpace E U :=
    DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let : IsManifold 𝓘(ℝ, E) ∞ U :=
    DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro hp γ F R y v c hPole hFdiff hFpar hFON hFperp hRmatch hRcont hRsym
    hsol hc hy hya hyc hne hactualIndex
  have hnonneg : ∀ a ∈ Ioo (0 : ℝ) 1,
      ∀ Z : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ Z → Z a = 0 → Z 1 = 0 →
        0 ≤ DifferentialGeometry.Analysis.ODE.indexForm R a 1
          Z (deriv Z) Z (deriv Z) := by
    intro a ha Z hZ hZa hZ1
    exact general_indexForm_nonneg_of_perpFrame_indexForm_nonneg
      k γ F R hFdiff hFpar hFON hRmatch a ha Z hZ
      (hactualIndex a ha Z hZ hZa hZ1)
  exact DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn.not_conjugate_of_indexForm_nonneg_shifted
    hsol hRcont hRsym hy hya hne hnonneg c hc hyc

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

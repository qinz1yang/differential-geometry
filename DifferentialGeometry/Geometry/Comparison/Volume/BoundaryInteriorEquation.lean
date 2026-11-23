module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryInteriorAtlas_geodesicEquation_iff (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    ∀ (γ : ℝ → U) (t : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ t →
      (HasGeodesicEquationAt (boundaryInteriorAtlasMetric g) γ t ↔
        HasGeodesicEquationAt g (fun s => (γ s : M)) t) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  intro γ t hγ
  constructor
  · exact boundaryInteriorAtlas_geodesicEquation g γ t hγ
  · intro hgeo
    have hold := (boundaryOpen_geodesicEquation_iff (g := g) (U := U)
      (γ := γ) (t := t) (γ t).property).mpr hgeo
    have hmapped : HasGeodesicEquationAt (g.restrictOpen U)
        (fun s => Φ.symm (γ s)) t := hold
    exact geoEq_of_mapCrossAt (g.restrictOpen U) Φ.symm γ t hγ hmapped

theorem boundaryInteriorAtlas_flow_matches (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ (γ : ℝ → U) (r : ℝ), 0 < r →
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ (Metric.ball 0 r) →
      (∀ s ∈ Metric.ball 0 r, HasGeodesicEquationAt g (fun t => (γ t : M)) s) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧
        ∀ s ∈ Metric.ball 0 ε,
          ((⟨γ 0, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 1⟩ : TangentBundle 𝓘(ℝ, E) U), s)
            ∈ k.geodesicFlowDomain ∧
          ((k.geodesicFlow
            (⟨γ 0, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 1⟩ : TangentBundle 𝓘(ℝ, E) U)
              s).proj : M) = (γ s : M) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro γ r hr hγ hgeo
  let seed : TangentBundle 𝓘(ℝ, E) U := ⟨γ 0, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 1⟩
  let η : ℝ → U := fun s => (k.geodesicFlow seed s).proj
  have hzero := k.mem_geodesicFlowDomain_zero (r := ⊤) le_top seed
  have hopen := k.isOpen_geodesicFlowDomain (r := ⊤) le_top
  have hdomain : {s : ℝ | (seed, s) ∈ k.geodesicFlowDomain} ∈ 𝓝 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hzero)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hdomain
  let ε := min r δ
  have hε : 0 < ε := lt_min hr hδ
  have her : ε ≤ r := min_le_left r δ
  have heδ : ε ≤ δ := min_le_right r δ
  have hsub : Metric.ball (0 : ℝ) ε ⊆ Metric.ball 0 r := _root_.Metric.ball_subset_ball her
  have hflow (s : ℝ) (hs : s ∈ Metric.ball 0 ε) :
      (seed, s) ∈ k.geodesicFlowDomain := hδsub (_root_.Metric.ball_subset_ball heδ hs)
  have hηgeo : IsGeodesicOn k η (Metric.ball 0 ε) := by
    intro s hs
    have hi := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow
      k (γ 0) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 1)
    exact (hi.isGeodesicAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds (hflow s hs))).hasGeodesicEquationAt
  have hγgeo : IsGeodesicOn k γ (Metric.ball 0 ε) := by
    intro s hs
    exact (boundaryInteriorAtlas_geodesicEquation_iff g γ s
      (hγ.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hs)))).mpr (hgeo s (hsub hs))
  have hηcont : ContinuousOn η (Metric.ball 0 ε) := by
    intro s hs
    have hc := (k.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top (hflow s hs)).continuousAt
    exact hc.continuousWithinAt
  have hγcont : ContinuousOn γ (Metric.ball 0 ε) := hγ.continuousOn.mono hsub
  have hinitial : η 0 = γ 0 := by
    change (k.geodesicFlow seed 0).proj = γ 0
    exact congrArg (fun q : TangentBundle 𝓘(ℝ, E) U => q.proj)
      (k.geodesicFlow_zero (r := ⊤) le_top seed)
  have hvelocity : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 1 : E) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 1 := by
    have hder := (k.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top hzero).mfderiv
    have happ := congrArg (fun A : ℝ →L[ℝ] E => A 1) hder
    have hv : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 1 : E) =
        (k.geodesicFlow seed 0).snd := by
      change (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 1 : E) =
        (1 : ℝ) • (k.geodesicFlow seed 0).snd at happ
      simpa only [one_smul] using happ
    have hf := congrArg (fun q : TangentBundle 𝓘(ℝ, E) U => (q.snd : E))
      (k.geodesicFlow_zero (r := ⊤) le_top seed)
    exact hv.trans hf
  have heq := geo_eqOn_of_initial k Metric.isOpen_ball (convex_ball (0 : ℝ) ε).isPreconnected
    (Metric.mem_ball_self hε) hηgeo hγgeo hηcont hγcont hinitial hvelocity
  refine ⟨ε, hε, her, ?_⟩
  intro s hs
  exact ⟨hflow s hs, congrArg (fun x : U => (x : M)) (heq hs)⟩

omit ambientFinite manifoldT2 in
theorem boundaryInteriorAtlas_smooth_iff :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    ∀ (γ : ℝ → U) (t : ℝ),
      ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ t ↔
        ContMDiffAt 𝓘(ℝ) I ∞ (fun s => (γ s : M)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  dsimp only
  intro γ t
  constructor
  · intro hγ
    have hval := DifferentialGeometry.Manifold.contMDiff_intrinsicInterior_val
      I ∞ (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    exact hval.contMDiffAt.comp t hγ
  · intro hγ
    have hold : ContMDiffAt 𝓘(ℝ) I ∞ γ t :=
      (ContMDiffAt.subtypeVal_comp_iff U γ t).mp hγ
    have hnew := Φ.contMDiff.contMDiffAt.comp t hold
    exact hnew

theorem boundaryInteriorAtlas_original_flow_matches (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ (γ : ℝ → U) (r : ℝ), 0 < r →
      ContMDiffOn 𝓘(ℝ) I ∞ (fun t => (γ t : M)) (Metric.ball 0 r) →
      (∀ s ∈ Metric.ball 0 r, HasGeodesicEquationAt g (fun t => (γ t : M)) s) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧
        ∀ s ∈ Metric.ball 0 ε,
          ((⟨γ 0, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 1⟩ : TangentBundle 𝓘(ℝ, E) U), s)
            ∈ k.geodesicFlowDomain ∧
          ((k.geodesicFlow
            (⟨γ 0, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 1⟩ : TangentBundle 𝓘(ℝ, E) U)
              s).proj : M) = (γ s : M) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  dsimp only
  intro γ r hr hγ hgeo
  have hnew : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ (Metric.ball 0 r) := by
    intro s hs
    exact ((boundaryInteriorAtlas_smooth_iff γ s).mpr
      (hγ.contMDiffAt (Metric.isOpen_ball.mem_nhds hs))).contMDiffWithinAt
  exact boundaryInteriorAtlas_flow_matches g γ r hr hnew hgeo

theorem boundary_original_launch_flow (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ (γ : ℝ → M) (T : ℝ), 0 < T → ContMDiffOn 𝓘(ℝ) I ∞ γ (Ioo 0 T) →
      (∀ t ∈ Ioo 0 T, HasGeodesicEquationAt g γ t) →
      (∀ t ∈ Ioo 0 T, I.IsInteriorPoint (γ t)) →
      ∃ seed : TangentBundle 𝓘(ℝ, E) U, ∃ ε : ℝ,
        0 < ε ∧ ε ≤ T / 4 ∧ (seed.proj : M) = γ (T / 2) ∧
        (∀ s ∈ Metric.ball 0 ε, (seed, s) ∈ k.geodesicFlowDomain ∧
          ((k.geodesicFlow seed s).proj : M) = γ (s + T / 2)) ∧
        ∀ s : ℝ, (seed, s) ∈ k.geodesicFlowDomain →
          ContMDiffAt 𝓘(ℝ) I ∞ (fun t => ((k.geodesicFlow seed t).proj : M)) s ∧
          HasGeodesicEquationAt g (fun t => ((k.geodesicFlow seed t).proj : M)) s ∧
          I.IsInteriorPoint ((k.geodesicFlow seed s).proj : M) := by
  classical
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro γ T hT hγ hgeo henter
  let a := T / 2
  let r := T / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  have ha : a ∈ Ioo 0 T := by dsimp only [a]; constructor <;> linarith
  let p : U := ⟨γ a, henter a ha⟩
  let ρ : ℝ → U := fun s =>
    if hs : I.IsInteriorPoint (γ (s + a)) then ⟨γ (s + a), hs⟩ else p
  have htime (s : ℝ) (hs : s ∈ Metric.ball 0 r) : s + a ∈ Ioo 0 T := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
    dsimp only [r] at hs
    dsimp only [a]
    constructor <;> linarith
  have hρ (s : ℝ) (hs : s ∈ Metric.ball 0 r) : (ρ s : M) = γ (s + a) := by
    dsimp only [ρ]
    rw [dite_eq_left (henter (s + a) (htime s hs))]
  have hev (s : ℝ) (hs : s ∈ Metric.ball 0 r) :
      (fun t => (ρ t : M)) =ᶠ[𝓝 s] (fun t => γ (t + a)) :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) (fun t ht => hρ t ht)
  have hρsmooth : ContMDiffOn 𝓘(ℝ) I ∞ (fun t => (ρ t : M)) (Metric.ball 0 r) := by
    intro s hs
    have hshift : ContMDiffAt 𝓘(ℝ) I ∞ (fun t => γ (t + a)) s :=
      (hγ.contMDiffAt (isOpen_Ioo.mem_nhds (htime s hs))).comp s
        (contMDiffAt_id.add contMDiffAt_const)
    exact (hshift.congr_of_eventuallyEq (hev s hs)).contMDiffWithinAt
  have hρgeo (s : ℝ) (hs : s ∈ Metric.ball 0 r) :
      HasGeodesicEquationAt g (fun t => (ρ t : M)) s := by
    have hshift : HasGeodesicEquationAt g (fun t => γ (t + a)) s := by
      simpa only [one_mul] using hasGeodesicEquationAt_comp_affine
        (c := 1) (d := a) (t := s) (by simpa only [one_mul] using hgeo (s + a) (htime s hs))
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at (hρ s hs) (hev s hs) hshift
  obtain ⟨ε, hε, her, hmatch⟩ :=
    boundaryInteriorAtlas_original_flow_matches g ρ r hr hρsmooth hρgeo
  let seed : TangentBundle 𝓘(ℝ, E) U := ⟨ρ 0, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) ρ 0 1⟩
  have hbase : (seed.proj : M) = γ a := by
    simpa only [seed, zero_add] using hρ 0 (Metric.mem_ball_self hr)
  obtain ⟨hdomain, hmap, hequation⟩ := boundaryInteriorAtlas_geodesicFlow g
  refine ⟨seed, ε, hε, her, hbase, ?_, ?_⟩
  · intro s hs
    have hsr : s ∈ Metric.ball 0 r := _root_.Metric.ball_subset_ball her hs
    exact ⟨(hmatch s hs).1, (hmatch s hs).2.trans (hρ s hsr)⟩
  · intro s hs
    have hsmooth : ContMDiffAt 𝓘(ℝ) I ∞
        (fun t => ((k.geodesicFlow seed t).proj : M)) s :=
      (hmap.contMDiffAt (hdomain.mem_nhds hs)).comp s
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact ⟨hsmooth, hequation seed s hs, ((k.geodesicFlow seed s).proj).property⟩

theorem boundary_original_launch_continuation (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ (γ : ℝ → M) (T : ℝ), 0 < T → ContMDiffOn 𝓘(ℝ) I ∞ γ (Ioo 0 T) →
      (∀ t ∈ Ioo 0 T, HasGeodesicEquationAt g γ t) →
      (∀ t ∈ Ioo 0 T, I.IsInteriorPoint (γ t)) →
      ∃ seed : TangentBundle 𝓘(ℝ, E) U, ∃ R : ℝ → M,
        (seed.proj : M) = γ (T / 2) ∧ R 0 = γ 0 ∧
        (∀ t ≤ T / 2, R t = γ t) ∧
        (∀ t > T / 2, R t = ((k.geodesicFlow seed (t - T / 2)).proj : M)) ∧
        IsOpen {t : ℝ | 0 < t ∧ (t < T / 2 ∨ (seed, t - T / 2) ∈ k.geodesicFlowDomain)} ∧
        ∀ t : ℝ, 0 < t → (t < T / 2 ∨ (seed, t - T / 2) ∈ k.geodesicFlowDomain) →
          ContMDiffAt 𝓘(ℝ) I ∞ R t ∧ HasGeodesicEquationAt g R t ∧ I.IsInteriorPoint (R t) := by
  classical
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro γ T hT hγ hgeo henter
  obtain ⟨seed, ε, hε, heT, hbase, hmatch, hfull⟩ :=
    boundary_original_launch_flow g γ T hT hγ hgeo henter
  let a := T / 2
  let η : ℝ → M := fun t => ((k.geodesicFlow seed (t - a)).proj : M)
  let R : ℝ → M := fun t => if t ≤ a then γ t else η t
  have ha : 0 < a := by dsimp only [a]; positivity
  have haT : a < T := by dsimp only [a]; linarith
  have hηsmooth (t : ℝ) (ht : (seed, t - a) ∈ k.geodesicFlowDomain) :
      ContMDiffAt 𝓘(ℝ) I ∞ η t := by
    have htime : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ℝ => s - a) t :=
      contMDiffAt_id.sub contMDiffAt_const
    have houter : ContMDiffAt 𝓘(ℝ) I ∞
        (fun s : ℝ => ((k.geodesicFlow seed s).proj : M)) (t - a) :=
      (hfull (t - a) ht).1
    exact houter.comp (f := fun s : ℝ => s - a) t htime
  have hηgeo (t : ℝ) (ht : (seed, t - a) ∈ k.geodesicFlowDomain) :
      HasGeodesicEquationAt g η t := by
    simpa only [η, one_mul, sub_eq_add_neg] using hasGeodesicEquationAt_comp_affine
      (c := 1) (d := -a) (t := t)
      (by simpa only [one_mul, sub_eq_add_neg] using (hfull (t - a) ht).2.1)
  have hηinterior (t : ℝ) (ht : (seed, t - a) ∈ k.geodesicFlowDomain) :
      I.IsInteriorPoint (η t) := (hfull (t - a) ht).2.2
  have hjoin : R =ᶠ[𝓝 a] η := by
    filter_upwards [Metric.ball_mem_nhds a hε] with t ht
    by_cases hta : t ≤ a
    · have hs : t - a ∈ Metric.ball (0 : ℝ) ε := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
      have heq := (hmatch (t - a) hs).2.symm
      change (if t ≤ a then γ t else η t) = η t
      rw [ite_eq_left hta]
      simpa only [a, sub_add_cancel] using heq
    · change (if t ≤ a then γ t else η t) = η t
      rw [ite_eq_right hta]
  have hopen : IsOpen {t : ℝ | 0 < t ∧ (t < a ∨
      (seed, t - a) ∈ k.geodesicFlowDomain)} := by
    change IsOpen (Ioi (0 : ℝ) ∩ (Iio a ∪
      (fun t : ℝ => (seed, t - a)) ⁻¹' k.geodesicFlowDomain))
    exact isOpen_Ioi.inter (isOpen_Iio.union
      ((k.isOpen_geodesicFlowDomain (r := ⊤) le_top).preimage
        (continuous_const.prodMk (continuous_id.sub continuous_const))))
  refine ⟨seed, R, hbase, ?_, ?_, ?_, hopen, ?_⟩
  · change (if 0 ≤ a then γ 0 else η 0) = γ 0
    rw [ite_eq_left ha.le]
  · intro t ht
    exact ite_eq_left ht
  · intro t ht
    exact ite_eq_right (not_le.mpr ht)
  · intro t ht hdomain
    by_cases hta : t < a
    · have htT : t ∈ Ioo 0 T := ⟨ht, hta.trans haT⟩
      have hev : R =ᶠ[𝓝 t] γ := by
        filter_upwards [isOpen_Iio.mem_nhds hta] with s hs
        exact ite_eq_left hs.le
      have hsmooth := (hγ.contMDiffAt (isOpen_Ioo.mem_nhds htT)).congr_of_eventuallyEq hev
      have hequation := HasGeodesicEquationAt.congr_of_eventuallyEq_at
        hev.eq_of_nhds hev (hgeo t htT)
      have hinterior : I.IsInteriorPoint (R t) := by
        rw [hev.eq_of_nhds]
        exact henter t htT
      exact ⟨hsmooth, hequation, hinterior⟩
    · have hflow : (seed, t - a) ∈ k.geodesicFlowDomain := hdomain.resolve_left hta
      have hev : R =ᶠ[𝓝 t] η := by
        by_cases hat : a < t
        · filter_upwards [isOpen_Ioi.mem_nhds hat] with s hs
          exact ite_eq_right (not_le.mpr hs)
        · have htaeq : t = a := le_antisymm (le_of_not_gt hat) (le_of_not_gt hta)
          rw [htaeq]
          exact hjoin
      have hsmooth := (hηsmooth t hflow).congr_of_eventuallyEq hev
      have hequation := HasGeodesicEquationAt.congr_of_eventuallyEq_at
        hev.eq_of_nhds hev (hηgeo t hflow)
      have hinterior : I.IsInteriorPoint (R t) := by
        rw [hev.eq_of_nhds]
        exact hηinterior t hflow
      exact ⟨hsmooth, hequation, hinterior⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

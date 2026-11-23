module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Calculus.LocalExtrema
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryChartDistance
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryChartGeodesic
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryHessianNeighborhood
public import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
public import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
public import Mathlib.Analysis.Convex.Deriv
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Boundary.ConvexContact
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

theorem boundary_geodesic_zero_contact (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (u : E → ℝ) (γ : ℝ → E) (t : ℝ) (hu : ContDiffAt ℝ 2 u (γ t))
    (hγ : ContDiffAt ℝ 2 γ t) (hgeo : HasGeodesicEquationAt g γ t)
    (hzero : u (γ t) = 0) (hinside : ∀ᶠ s in 𝓝 t, 0 ≤ u (γ s))
    (hvel : deriv γ t ≠ 0)
    (hneg : ∀ v : E, fderiv ℝ u (γ t) v = 0 → v ≠ 0 →
      abstractHessian g u (γ t) v v < 0) : False := by
  have hud : DifferentiableAt ℝ u (γ t) := hu.differentiableAt (by norm_num)
  have hγd : DifferentiableAt ℝ γ t := hγ.differentiableAt (by norm_num)
  have hder : HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (deriv γ t)) t :=
    hud.hasFDerivAt.comp_hasDerivAt t hγd.hasDerivAt
  have hmin : IsLocalMin (u ∘ γ) t := by
    filter_upwards [hinside] with s hs
    simpa only [Function.comp_apply, hzero] using hs
  have htangent : fderiv ℝ u (γ t) (deriv γ t) = 0 :=
    hmin.hasDerivAt_eq_zero hder
  have hH := abstractHessian_apply_velocity_of_hasGeodesicEquationAt g
    hu.contMDiffAt hγ.contMDiffAt BoundarylessManifold.isInteriorPoint hgeo
  have hvelocity : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t
      ((NormedSpace.fromTangentSpace t).symm 1) = deriv γ t := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ γ t 1 = deriv γ t
    exact fderiv_apply_one_eq_deriv
  dsimp only at hH
  rw [hvelocity] at hH
  have hsecond : deriv (deriv (u ∘ γ)) t < 0 := by
    have hn := hneg (deriv γ t) htangent hvel
    rw [hH] at hn
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hn
  have hmax := hmin.neg.deriv_deriv_nonpos hder.continuousAt.neg
  have hinner : deriv (fun s => -(u ∘ γ) s) = fun s => -deriv (u ∘ γ) s := by
    funext s
    exact deriv.neg
  have houter : deriv (fun s => -deriv (u ∘ γ) s) t =
      -deriv (deriv (u ∘ γ)) t := deriv.neg
  rw [hinner, houter] at hmax
  linarith

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

theorem boundary_geodesic_concave (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u : E → ℝ)
    (hu : ContDiff ℝ ∞ u) (γ : ℝ → E) (a b : ℝ)
    (hcont : ContinuousOn γ (Icc a b)) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hgeo : IsGeodesicOn g γ (Ioo a b))
    (hH : ∀ t ∈ Ioo a b, ∀ v : E, v ≠ 0 → abstractHessian g u (γ t) v v < 0) :
    ConcaveOn ℝ (Icc a b) (u ∘ γ) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hc2 : ContDiffOn ℝ 2 (u ∘ γ) (Ioo a b) :=
    hu2.contDiffOn.comp hγ (fun t ht => mem_univ (γ t))
  have hc1 : ContDiffOn ℝ 1 (deriv (u ∘ γ)) (Ioo a b) :=
    hc2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  apply concaveOn_of_deriv2_nonpos (convex_Icc a b)
    (hu.continuous.comp_continuousOn hcont)
  · simpa only [interior_Icc] using hc2.differentiableOn (by norm_num)
  · simpa only [interior_Icc] using hc1.differentiableOn (by norm_num)
  · intro t ht
    rw [interior_Icc] at ht
    have hγt : ContDiffAt ℝ 2 γ t := (hγ t ht).contDiffAt (isOpen_Ioo.mem_nhds ht)
    have hscalar := abstractHessian_apply_velocity_of_hasGeodesicEquationAt g
      hu2.contDiffAt.contMDiffAt hγt.contMDiffAt BoundarylessManifold.isInteriorPoint (hgeo t ht)
    have hvelocity : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t
        ((NormedSpace.fromTangentSpace t).symm 1) = deriv γ t := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ γ t 1 = deriv γ t
      exact fderiv_apply_one_eq_deriv
    dsimp only at hscalar
    rw [hvelocity] at hscalar
    have hn : abstractHessian g u (γ t) (deriv γ t) (deriv γ t) ≤ 0 := by
      by_cases hv : deriv γ t = 0
      · have hz : abstractHessian g u (γ t) (0 : E) (0 : E) = 0 := by
          exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) (γ t) →L[ℝ] ℝ => L 0)
            (abstractHessian g u (γ t)).map_zero
        have heq := congrArg (fun v : E => abstractHessian g u (γ t) v v) hv
        exact (heq.trans hz).le
      · exact (hH t ht (deriv γ t) hv).le
    have hnonpos : iteratedDeriv 2 (u ∘ γ) t ≤ 0 := hscalar ▸ hn
    simpa only [iteratedDeriv_eq_iterate] using hnonpos

theorem boundary_geodesic_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u : E → ℝ)
    (hu : ContDiff ℝ ∞ u) (γ : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hgeo : IsGeodesicOn g γ (Ioo a b))
    (hH : ∀ t ∈ Ioo a b, ∀ v : E, v ≠ 0 → abstractHessian g u (γ t) v v < 0)
    (ha : 0 ≤ u (γ a)) (hb : 0 ≤ u (γ b)) : ∀ t ∈ Icc a b, 0 ≤ u (γ t) := by
  have hc := boundary_geodesic_concave g u hu γ a b hcont hγ hgeo hH
  have hsegment := (hc.convex_ge 0).segment_subset
    ⟨⟨le_rfl, hab⟩, ha⟩ ⟨⟨hab, le_rfl⟩, hb⟩
  intro t ht
  exact (hsegment (Icc_subset_segment ht)).2

theorem boundary_geodesic_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u : E → ℝ)
    (hu : ContDiff ℝ ∞ u) (γ : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hgeo : IsGeodesicOn g γ (Ioo a b))
    (hH : ∀ t ∈ Ioo a b, ∀ v : E, v ≠ 0 → abstractHessian g u (γ t) v v < 0)
    (hvel : ∀ t ∈ Ioo a b, deriv γ t ≠ 0)
    (ha : 0 ≤ u (γ a)) (hb : 0 ≤ u (γ b)) : ∀ t ∈ Ioo a b, 0 < u (γ t) := by
  have hnonneg := boundary_geodesic_nonneg g u hu γ a b hab hcont hγ hgeo hH ha hb
  intro t ht
  by_contra hn
  have hzero : u (γ t) = 0 :=
    le_antisymm (le_of_not_gt hn) (hnonneg t (Ioo_subset_Icc_self ht))
  have hinside : ∀ᶠ s in 𝓝 t, 0 ≤ u (γ s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hnonneg s (Ioo_subset_Icc_self hs)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hγt := (hγ t ht).contDiffAt (isOpen_Ioo.mem_nhds ht)
  apply boundary_geodesic_zero_contact g u γ t hu2.contDiffAt hγt (hgeo t ht)
    hzero hinside (hvel t ht)
  intro v htangent hv
  exact hH t ht v hv

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  [ambientDimension : NeZero (Module.finrank ℝ E)]

theorem exists_boundary_short_segment (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (p : E) (O : Set E) (hO : IsOpen O) (hp : p ∈ O) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ riemannianClosedBallOf g p r,
      ∀ b ∈ riemannianClosedBallOf g p r, ∃ γ : ℝ → E,
        γ 0 = a ∧ γ 1 = b ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O) ∧
        metricPathELength g γ 0 1 = riemannianEDistOf g a b ∧
        IsGeodesicOn g γ (Icc (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.inner (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1) = (riemannianEDistOf g a b).toReal ^ 2 := by
  obtain ⟨R, hR, hK, hKO⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds g p (hO.mem_nhds hp)
  let r : ℝ := R / 4
  have hr : 0 < r := div_pos hR (by norm_num)
  have hsum : ENNReal.ofReal r + (ENNReal.ofReal (2 * r) + ENNReal.ofReal r) =
      ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * r) hr.le,
      ← ENNReal.ofReal_add hr.le (by positivity : 0 ≤ 2 * r + r)]
    congr 1
    dsimp only [r]
    ring
  refine ⟨r, hr, ?_⟩
  intro a ha b hb
  change riemannianEDistOf g p a ≤ ENNReal.ofReal r at ha
  change riemannianEDistOf g p b ≤ ENNReal.ofReal r at hb
  have hap : riemannianEDistOf g a p ≤ ENNReal.ofReal r := by
    simpa only [riemannianEDistOf_comm g a p] using ha
  have habound : riemannianEDistOf g a b ≤ ENNReal.ofReal (2 * r) := by
    have h := (riemannianEDistOf_triangle g a p b).trans (add_le_add hap hb)
    simpa only [two_mul, ENNReal.ofReal_add hr.le hr.le] using h
  have hfinite : riemannianEDistOf g a b ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top habound
  have htrap : ∀ η : ℝ → E,
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 η (Icc (0 : ℝ) 1) → η 0 = a → η 1 = b →
      metricPathELength g η 0 1 ≤ riemannianEDistOf g a b + ENNReal.ofReal r →
      ∀ s ∈ Icc (0 : ℝ) 1, η s ∈ riemannianClosedBallOf g p R := by
    intro η hη hstart hend hnear s hs
    have hprefix := edistOf_le_metricPathELength g hs.1
      (hη.mono (Icc_subset_Icc le_rfl hs.2))
    rw [hstart] at hprefix
    have hprefixTotal :=
      (hprefix.trans (metricPathELength_mono g η le_rfl hs.2)).trans hnear
    have hbound := (riemannianEDistOf_triangle g p a (η s)).trans
      (add_le_add ha hprefixTotal)
    change riemannianEDistOf g p (η s) ≤ ENNReal.ofReal R
    calc
      _ ≤ ENNReal.ofReal r + (riemannianEDistOf g a b + ENNReal.ofReal r) := hbound
      _ ≤ ENNReal.ofReal r + (ENNReal.ofReal (2 * r) + ENNReal.ofReal r) :=
        by simpa only [add_assoc] using
          add_le_add_left (add_le_add_right habound (ENNReal.ofReal r)) (ENNReal.ofReal r)
      _ = ENNReal.ofReal R := hsum
  obtain ⟨γ, hstart, hend, hsmooth, hmem, hlength, hsub, hgeo, hspeed⟩ :=
    exists_smooth_geodesic_minimizer_of_compact_trapping g hK hr hfinite htrap
  exact ⟨γ, hstart, hend, hsmooth, fun t ht => hKO (hmem t ht), hlength, hgeo, hspeed⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  [ambientDimension : NeZero (Module.finrank ℝ E)]

omit ambientFinite ambientDimension in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem boundary_ambient_edist_separates
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (a b : E)
    (hzero : riemannianEDistOf g a b = 0) : a = b := by
  let ambientMetric : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  let ambientContinuous : IsContinuousRiemannianBundle E
      (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun x v w => rfl⟩⟩
  let em : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  apply em.eq_of_edist_eq_zero
  exact hzero

theorem exists_boundary_convex_segment (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (p : E) (hp : u p = 0) (O : Set E)
    (hO : IsOpen O) (hpO : p ∈ O)
    (hH : ∀ v : E, fderiv ℝ u p v = 0 → v ≠ 0 → abstractHessian g u p v v < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ riemannianClosedBallOf g p r,
      ∀ b ∈ riemannianClosedBallOf g p r, a ≠ b → 0 ≤ u a → 0 ≤ u b →
      ∃ γ : ℝ → E, γ 0 = a ∧ γ 1 = b ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O) ∧
        metricPathELength g γ 0 1 = riemannianEDistOf g a b ∧
        IsGeodesicOn g γ (Icc (0 : ℝ) 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u (γ t) := by
  obtain ⟨C, δ, hc, hδ, hnegative, hsign⟩ :=
    exists_boundary_defining_hessian_neighborhood g u hu p hp hH
  let F : E → ℝ := fun y => u y - C * (u y) ^ 2
  have hF : ContDiff ℝ ∞ F := hu.sub (contDiff_const.mul (hu.pow 2))
  obtain ⟨r, hr, hsegments⟩ := exists_boundary_short_segment g p (Metric.ball p δ ∩ O)
    (Metric.isOpen_ball.inter hO) ⟨Metric.mem_ball_self hδ, hpO⟩
  refine ⟨r, hr, ?_⟩
  intro a ha b hb hab hua hub
  obtain ⟨γ, hstart, hend, hsmooth, hmem, hlength, hgeo, hspeed⟩ := hsegments a ha b hb
  have hzero : riemannianEDistOf g a b ≠ 0 := fun hz =>
    hab (boundary_ambient_edist_separates g a b hz)
  change riemannianEDistOf g p a ≤ ENNReal.ofReal r at ha
  change riemannianEDistOf g p b ≤ ENNReal.ofReal r at hb
  have hap : riemannianEDistOf g a p ≤ ENNReal.ofReal r := by
    simpa only [riemannianEDistOf_comm g a p] using ha
  have hbound := (riemannianEDistOf_triangle g a p b).trans (add_le_add hap hb)
  have hfinite : riemannianEDistOf g a b ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩) hbound
  have hd : 0 < (riemannianEDistOf g a b).toReal := ENNReal.toReal_pos hzero hfinite
  have hvelocity (t : ℝ) : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1 = deriv γ t := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ γ t 1 = deriv γ t
    exact fderiv_apply_one_eq_deriv
  have hvel : ∀ t ∈ Ioo (0 : ℝ) 1, deriv γ t ≠ 0 := by
    intro t ht hv
    let v : TangentSpace 𝓘(ℝ, E) (γ t) := mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1
    have hvzero : v = 0 := (hvelocity t).trans hv
    have hnormzero : g.inner (γ t) v v = 0 := by
      rw [hvzero, map_zero]
    have hs := hspeed t (Ioo_subset_Icc_self ht)
    exact (ne_of_gt (sq_pos_of_pos hd)) (hs.symm.trans hnormzero)
  have hfirst : 0 ≤ F (γ 0) := (hsign (γ 0) (hmem 0 (by norm_num)).1).mpr
    (by simpa only [hstart] using hua)
  have hlast : 0 ≤ F (γ 1) := (hsign (γ 1) (hmem 1 (by norm_num)).1).mpr
    (by simpa only [hend] using hub)
  have hγ2 : ContDiffOn ℝ 2 γ (Ioo (0 : ℝ) 1) :=
    ((contMDiff_iff_contDiff.mp hsmooth).of_le (by simp)).contDiffOn
  have hpos := boundary_geodesic_pos g F hF γ 0 1 (by norm_num)
    hsmooth.continuous.continuousOn hγ2
    (fun t ht => hgeo t (Ioo_subset_Icc_self ht))
    (fun t ht v hv => hnegative (γ t) (hmem t (Ioo_subset_Icc_self ht)).1 v hv)
    hvel hfirst hlast
  refine ⟨γ, hstart, hend, hsmooth, fun t ht => (hmem t ht).2, hlength, hgeo, ?_⟩
  intro t ht
  exact (hpos t ht).trans_le (sub_le_self _ (mul_nonneg hc.le (sq_nonneg (u (γ t)))))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Manifold Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] {H : Type*}
  [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M]
  [manifoldCharts : ChartedSpace H M] [manifoldSmooth : IsManifold I ∞ M]

variable [ambientFinite : FiniteDimensional ℝ E] [manifoldT2 : T2Space M]

variable [ambientDimension : NeZero (Module.finrank ℝ E)]

open DifferentialGeometry.Geometry.Riemannian.Geodesic

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_boundaryChart_intrinsic_segment
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (p : M) (U : TopologicalSpace.Opens E) (hpU : extChartAt I p p ∈ U)
    (hU : (U : Set E) ⊆ I.symm ⁻¹' (chartAt H p).target)
    (hmetric : ∀ y ∈ (U : Set E) ∩ range I, ∀ v w : E,
      G.inner y v w = metricFlatModelInChart g p y v w)
    (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (hp : u (extChartAt I p p) = 0)
    (hdomain : ∀ y ∈ U, y ∈ range I ↔ 0 ≤ u y)
    (hinterior : ∀ y ∈ U, y ∈ interior (range I) ↔ 0 < u y)
    (hH : ∀ v : E, fderiv ℝ u (extChartAt I p p) v = 0 → v ≠ 0 →
      abstractHessian G u (extChartAt I p p) v v < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ riemannianClosedBallOf g p r,
      ∀ b ∈ riemannianClosedBallOf g p r, a ≠ b →
      riemannianEDistOf G (extChartAt I p a) (extChartAt I p b) =
        riemannianEDistOf g a b ∧ ∃ γ : ℝ → M,
        γ 0 = a ∧ γ 1 = b ∧ ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc 0 1) ∧
        metricPathELength g γ 0 1 = riemannianEDistOf g a b ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (γ t) ∧ HasGeodesicEquationAt g γ t := by
  obtain ⟨rD, hrD, hdist⟩ := exists_boundaryChart_edist_le g G p U hpU hmetric
  obtain ⟨rA, hrA, hsegments⟩ :=
    exists_boundary_convex_segment G u hu (extChartAt I p p) hp U U.isOpen hpU hH
  have hnb : (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' (U : Set E) ∈ 𝓝 p :=
    Filter.inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (U.isOpen.mem_nhds hpU))
  obtain ⟨rS, hrS, hsource⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds g p hnb
  let r : ℝ := min rD (min rA rS)
  have hr : 0 < r := lt_min hrD (lt_min hrA hrS)
  have hrDle : r ≤ rD := min_le_left _ _
  have hrAle : r ≤ rA := (min_le_right _ _).trans (min_le_left _ _)
  have hrSle : r ≤ rS := (min_le_right _ _).trans (min_le_right _ _)
  have hpball : p ∈ riemannianClosedBallOf g p rD := by
    change riemannianEDistOf g p p ≤ ENNReal.ofReal rD
    rw [riemannianEDistOf_self]
    exact bot_le
  refine ⟨r, hr, ?_⟩
  intro a ha b hb hab
  have hsmall {x : M} (hx : x ∈ riemannianClosedBallOf g p r) :
      x ∈ riemannianClosedBallOf g p rD ∧
      x ∈ (extChartAt I p).source ∧ extChartAt I p x ∈ U ∧
      extChartAt I p x ∈ riemannianClosedBallOf G (extChartAt I p p) rA := by
    have hxD : x ∈ riemannianClosedBallOf g p rD :=
      hx.trans (ENNReal.ofReal_le_ofReal hrDle)
    have hxS : x ∈ riemannianClosedBallOf g p rS :=
      hx.trans (ENNReal.ofReal_le_ofReal hrSle)
    have hc := hsource hxS
    refine ⟨hxD, hc.1, hc.2, ?_⟩
    exact (hdist p hpball x hxD).trans (hx.trans (ENNReal.ofReal_le_ofReal hrAle))
  obtain ⟨haD, haS, haU, haA⟩ := hsmall ha
  obtain ⟨hbD, hbS, hbU, hbA⟩ := hsmall hb
  have hcoordNe : extChartAt I p a ≠ extChartAt I p b := by
    intro heq
    have hh := congrArg (extChartAt I p).symm heq
    rw [(extChartAt I p).left_inv haS, (extChartAt I p).left_inv hbS] at hh
    exact hab hh
  have hua : 0 ≤ u (extChartAt I p a) :=
    (hdomain _ haU).mp (extChartAt_target_subset_range p ((extChartAt I p).map_source haS))
  have hub : 0 ≤ u (extChartAt I p b) :=
    (hdomain _ hbU).mp (extChartAt_target_subset_range p ((extChartAt I p).map_source hbS))
  obtain ⟨η, hstart, hend, hη, hmem, hlength, hgeo, hpos⟩ :=
    hsegments _ haA _ hbA hcoordNe hua hub
  have htarget : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ (extChartAt I p).target := by
    intro t ht
    rw [extChartAt_target]
    refine ⟨hU (hmem t ht), (hdomain _ (hmem t ht)).mpr ?_⟩
    by_cases hzero : t = 0
    · simpa only [hzero, hstart] using hua
    by_cases hone : t = 1
    · simpa only [hone, hend] using hub
    exact (hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), lt_of_le_of_ne ht.2 hone⟩).le
  have htargetInt : ∀ t ∈ Ioo (0 : ℝ) 1, η t ∈ interior (extChartAt I p).target := by
    intro t ht
    have hi : η t ∈ interior (range I) :=
      (hinterior _ (hmem t ⟨ht.1.le, ht.2.le⟩)).mpr (hpos t ht)
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset ((U.isOpen.inter isOpen_interior).mem_nhds
      ⟨hmem t ⟨ht.1.le, ht.2.le⟩, hi⟩)
    intro y hy
    rw [extChartAt_target]
    exact ⟨hU hy.1, interior_subset hy.2⟩
  let γ : ℝ → M := (extChartAt I p).symm ∘ η
  have hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm p).comp hη.contMDiffOn htarget
  have hγstart : γ 0 = a := by
    dsimp only [γ, Function.comp_apply]
    rw [hstart, (extChartAt I p).left_inv haS]
  have hγend : γ 1 = b := by
    dsimp only [γ, Function.comp_apply]
    rw [hend, (extChartAt I p).left_inv hbS]
  have hγlength : metricPathELength g γ 0 1 = riemannianEDistOf G
      (extChartAt I p a) (extChartAt I p b) := by
    exact (boundaryChart_symm_metricPathELength g G p η 0 1
      (hη.of_le (by simp)).contMDiffOn htargetInt (by
        intro t ht
        ext v w
        exact hmetric _ ⟨hmem t ⟨ht.1.le, ht.2.le⟩,
          extChartAt_target_subset_range p (htarget t ⟨ht.1.le, ht.2.le⟩)⟩ v w)).trans hlength
  have hlower := edistOf_le_metricPathELength g zero_le_one (hγ.of_le (by simp))
  rw [hγstart, hγend] at hlower
  refine ⟨le_antisymm (hdist a haD b hbD) (hlower.trans_eq hγlength),
    γ, hγstart, hγend, hγ, le_antisymm
    (hγlength.le.trans (hdist a haD b hbD)) hlower, ?_⟩
  intro t ht
  constructor
  · exact DifferentialGeometry.Manifold.isInteriorPoint_of_model_partialDiffeomorph I ∞
      (DifferentialGeometry.Manifold.interiorChart I ∞ p).symm (by simp) (htargetInt t ht)
  · exact boundaryChart_geodesicEquation g p G U hmetric η t
      ⟨hmem t ⟨ht.1.le, ht.2.le⟩, htargetInt t ht⟩ (hη t)
      (hgeo t ⟨ht.1.le, ht.2.le⟩)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Manifold Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] {H : Type*}
  [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M]
  [manifoldCharts : ChartedSpace H M] [manifoldSmooth : IsManifold I ∞ M]

variable [ambientFinite : FiniteDimensional ℝ E] [manifoldT2 : T2Space M]

variable [ambientDimension : NeZero (Module.finrank ℝ E)]

open DifferentialGeometry.Geometry.Riemannian.Geodesic

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem boundary_intrinsic_segment_zero_contact
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (p : M) (U : TopologicalSpace.Opens E) (hpU : extChartAt I p p ∈ U)
    (hU : (U : Set E) ⊆ I.symm ⁻¹' (chartAt H p).target)
    (hmetric : ∀ y ∈ (U : Set E) ∩ range I, ∀ v w : E,
      G.inner y v w = metricFlatModelInChart g p y v w)
    (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (hp : u (extChartAt I p p) = 0)
    (hdomain : ∀ y ∈ U, y ∈ range I ↔ 0 ≤ u y)
    (hinterior : ∀ y ∈ U, y ∈ interior (range I) ↔ 0 < u y)
    (hH : ∀ v : E, fderiv ℝ u (extChartAt I p p) v = 0 → v ≠ 0 →
      abstractHessian G u (extChartAt I p p) v v < 0)
    (f : ℝ → M) (t R : ℝ) (hft : f t = p) (hR : 0 < R)
    (hdist : ∀ s ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R,
      riemannianEDistOf g (f (t + s)) (f (t + v)) = ENNReal.ofReal |s - v|) : False := by
  obtain ⟨r, hr, hlocal⟩ := exists_boundaryChart_intrinsic_segment g G p U hpU hU
    hmetric u hu hp hdomain hinterior hH
  have hnb : (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' (U : Set E) ∈ 𝓝 p :=
    Filter.inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (U.isOpen.mem_nhds hpU))
  obtain ⟨rS, hrS, hsource⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds g p hnb
  let S : ℝ := min R (min r rS) / 2
  have hS : 0 < S := half_pos (lt_min hR (lt_min hr hrS))
  have hSR : S ≤ R := (half_le_self (lt_min hR (lt_min hr hrS)).le).trans
    (min_le_left _ _)
  have hSr : S ≤ r := ((half_le_self (lt_min hR (lt_min hr hrS)).le).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have hSrS : S ≤ rS := ((half_le_self (lt_min hR (lt_min hr hrS)).le).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  have hparam {s : ℝ} (hs : s ∈ Icc (-S) S) : s ∈ Icc (-R) R :=
    ⟨by linarith only [hs.1, hSR], hs.2.trans hSR⟩
  have hball (s : ℝ) (hs : s ∈ Icc (-S) S) :
      f (t + s) ∈ riemannianClosedBallOf g p S := by
    have hh := hdist 0 ⟨by linarith, hR.le⟩ s (hparam hs)
    rw [add_zero, hft, zero_sub, abs_neg] at hh
    change riemannianEDistOf g p (f (t + s)) ≤ ENNReal.ofReal S
    rw [hh]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr hs)
  have hstay (s : ℝ) (hs : s ∈ Icc (-S) S) :
      f (t + s) ∈ (extChartAt I p).source ∧ extChartAt I p (f (t + s)) ∈ U :=
    hsource ((hball s hs).trans (ENNReal.ofReal_le_ofReal hSrS))
  let ζ : ℝ → E := (extChartAt I p) ∘ f
  have hζdist (s : ℝ) (hs : s ∈ Icc (-S) S) (v : ℝ) (hv : v ∈ Icc (-S) S) :
      riemannianEDistOf G (ζ (t + s)) (ζ (t + v)) = ENNReal.ofReal |s - v| := by
    have hsball : f (t + s) ∈ riemannianClosedBallOf g p r :=
      (hball s hs).trans (ENNReal.ofReal_le_ofReal hSr)
    have hvball : f (t + v) ∈ riemannianClosedBallOf g p r :=
      (hball v hv).trans (ENNReal.ofReal_le_ofReal hSr)
    have heq : riemannianEDistOf G (ζ (t + s)) (ζ (t + v)) =
        riemannianEDistOf g (f (t + s)) (f (t + v)) := by
      by_cases hsame : f (t + s) = f (t + v)
      · simp only [ζ, Function.comp_apply, hsame, riemannianEDistOf_self]
      · exact (hlocal _ hsball _ hvball hsame).1
    exact heq.trans (hdist s (hparam hs) v (hparam hv))
  have hcompat : (letI : MetricSpace E := inducedMetricSpace G;
      ∀ x y : E, edist x y = riemannianEDistOf G x y) :=
    inducedMetricSpace_edist G
  have hζpoint : ζ t = extChartAt I p p := by
    simp only [ζ, Function.comp_apply, hft]
  have hzero : u (extChartAt I p p) = 0 := hp
  have hconv : ∀ v : TangentSpace 𝓘(ℝ, E) (extChartAt I p p),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) u (extChartAt I p p) v = 0 → v ≠ 0 →
      abstractHessian G u (extChartAt I p p) v v < 0 := by
    intro v hv hne
    apply hH v ?_ hne
    rw [mfderiv_eq_fderiv] at hv
    change (fderiv ℝ u (extChartAt I p p)) v = 0 at hv
    exact hv
  have hζdomain : ∀ s ∈ Icc (-S) S, 0 ≤ u (ζ (t + s)) := by
    intro s hs
    obtain ⟨hsS, hsU⟩ := hstay s hs
    exact (hdomain _ hsU).mp (extChartAt_target_subset_range p
      ((extChartAt I p).map_source hsS))
  exact DifferentialGeometry.Geometry.Boundary.not_metric_segment_of_strictly_convex_boundary
    (instMetricSpace := inducedMetricSpace G) (g := G) (p := extChartAt I p p) (u := u)
    (contMDiff_iff_contDiff.mpr hu) hzero hcompat hconv hζpoint hS hζdist hζdomain


end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

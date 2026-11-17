module

public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer
public import DifferentialGeometry.Analysis.InnerProductSpace.AnnulusPath
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
public import DifferentialGeometry.Geometry.Metric.Collar.CollarMetricControl
public import DifferentialGeometry.Geometry.Metric.Collar.TransverseShortcuts

@[expose] public section

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

theorem collarPath_bounds {x z : ThreeSpace} {R m τ : ℝ}
    (hxR : ‖x‖ ≤ R) (hzR : ‖z‖ ≤ R) (hm1 : 1 ≤ m) (hmx : m ≤ ‖x‖) (hmz : m ≤ ‖z‖)
    (hh : ‖z - x‖ ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    m ≤ ‖(1 + ‖z - x‖ ^ 2 * (τ * (1 - τ))) • (x + τ • (z - x))‖ ∧
    ‖(1 + ‖z - x‖ ^ 2 * (τ * (1 - τ))) • (x + τ • (z - x))‖ ≤ (1 + ‖z - x‖ ^ 2 / 4) * R ∧
    ‖(‖z - x‖ ^ 2 * (1 - 2 * τ)) • (x + τ • (z - x)) +
        (1 + ‖z - x‖ ^ 2 * (τ * (1 - τ))) • (z - x)‖ ≤ ‖z - x‖ * (R + 2) := by
  exact norm_smul_affine_interpolation_bounds hxR hzR hm1 hmx hmz hh hτ0 hτ1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CylinderReference.height_edist_le (C : CylinderReference) (x y : Cylinder) :
    ENNReal.ofReal |x.2 - y.2| ≤ riemannianEDistOf (C.metric 0) x y := by
  apply ofReal_abs_sub_le_riemannianEDistOf (C.metric 0) Prod.snd contMDiff_snd
  intro z v
  change (show ℝ from mfderiv CylinderModel 𝓘(ℝ, ℝ) Prod.snd z v) *
    (show ℝ from mfderiv CylinderModel 𝓘(ℝ, ℝ) Prod.snd z v) ≤ _
  rw [mfderiv_snd, C.inner_eq 0 le_rfl]
  change v.2 * v.2 ≤ 2 * (1 - 0) * inner ℝ
    (show ThreeSpace from mfderiv SphereModel Topology.Manifold.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) z.1 v.1)
    (show ThreeSpace from mfderiv SphereModel Topology.Manifold.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) z.1 v.1) + v.2 * v.2
  nlinarith [real_inner_self_nonneg (x :=
    (show ThreeSpace from mfderiv SphereModel Topology.Manifold.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) z.1 v.1))]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CylinderReference.axial_metricPathELength_le (C : CylinderReference) (p : Sphere 2)
    (a b : ℝ) :
    metricPathELength (C.metric 0) (fun u : ℝ => ((p, u) : Cylinder)) a b ≤
      ENNReal.ofReal (b - a) := by
  have hderiv : ∀ u : ℝ,
      mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1 =
        ((0, 1) : TangentSpace CylinderModel ((p, u) : Cylinder)) := by
    intro u
    rw [mfderiv_prod_right (x₀ := p) (y₀ := u)]
    rfl
  have hinner : ∀ u : ℝ, (C.metric 0).inner ((p, u) : Cylinder)
      (mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1)
      (mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1) = 1 := by
    intro u
    have h := C.inner_eq 0 le_rfl ((p, u) : Cylinder)
      (((0, 1)) : TangentSpace CylinderModel ((p, u) : Cylinder))
      (((0, 1)) : TangentSpace CylinderModel ((p, u) : Cylinder))
    rw [hderiv u]
    rw [h]
    change 2 * (1 - 0) * inner ℝ
        ((mfderiv SphereModel Topology.Manifold.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) p)
          (0 : TangentSpace SphereModel p))
        ((mfderiv SphereModel Topology.Manifold.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) p)
          (0 : TangentSpace SphereModel p)) + (1 : ℝ) * 1 = 1
    rw [map_zero]
    simp
  rw [metricPathELength_eq]
  refine le_of_eq ?_
  calc ∫⁻ u in Set.Ioo a b, ENNReal.ofReal (Real.sqrt
        ((C.metric 0).inner ((p, u) : Cylinder)
          (mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1)
          (mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1)))
      = ∫⁻ _u in Set.Ioo a b, ENNReal.ofReal 1 := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
        rw [hinner u, Real.sqrt_one]
    _ = ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        simp

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]

theorem collar_axial_segment_edist_le (C : CylinderReference)
    (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder M ∞)
    {U : Set Cylinder} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    (cmp : Metric.Comparison.MetricComparisonOn h g F U times order eps) (hmetric : h 0 = C.metric 0)
    (heps : 0 ≤ eps) (hzero : 0 ∈ times) (hsource : U ⊆ F.source)
    (p : Sphere 2) {a b : ℝ} (hsegment : ∀ u ∈ uIcc a b, (p, u) ∈ U) :
    riemannianEDistOf (g 0) (F (p, a)) (F (p, b)) ≤
      ENNReal.ofReal (Real.sqrt (1 + eps) * |a - b|) := by
  have key : ∀ {a b : ℝ}, a ≤ b → (∀ u ∈ Icc a b, (p, u) ∈ U) →
      riemannianEDistOf (g 0) (F (p, a)) (F (p, b)) ≤
        ENNReal.ofReal (Real.sqrt (1 + eps) * (b - a)) := by
    intro a b hab hU
    have hconst : ContMDiffOn 𝓘(ℝ, ℝ) SphereModel 1 (fun _ : ℝ => p) (Set.Icc a b) :=
      contMDiffOn_const
    have hid : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun u : ℝ => u) (Set.Icc a b) :=
      contMDiffOn_id
    have hgamma : ContMDiffOn 𝓘(ℝ, ℝ) CylinderModel 1 (fun u : ℝ => ((p, u) : Cylinder))
        (Set.Icc a b) :=
      hconst.prodMk hid
    have hFgamma : ContMDiffOn 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel 1
        ((F : Cylinder → M) ∘ (fun u : ℝ => ((p, u) : Cylinder))) (Set.Icc a b) :=
      (F.contMDiffOn_toFun.of_le (by simp)).comp hgamma fun u hu => hsource (hU u hu)
    have hedge := edistOf_le_metricPathELength (g 0) hab hFgamma
    have hlen := (DifferentialGeometry.Geometry.Metric.Collar.collar_pathELength_bounds
      C g F cmp hmetric heps hzero hsource hgamma hU).2
    have hmodel := CylinderReference.axial_metricPathELength_le C p a b
    calc riemannianEDistOf (g 0) (F (p, a)) (F (p, b))
        ≤ metricPathELength (g 0) ((F : Cylinder → M) ∘
            (fun u : ℝ => ((p, u) : Cylinder))) a b := hedge
      _ ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) *
            metricPathELength (C.metric 0) (fun u : ℝ => ((p, u) : Cylinder)) a b := hlen
      _ ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) * ENNReal.ofReal (b - a) :=
            mul_le_mul' le_rfl hmodel
      _ = ENNReal.ofReal (Real.sqrt (1 + eps) * (b - a)) :=
            (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  rcases le_total a b with hab | hba
  · have hh := key hab (fun u hu => hsegment u (by rwa [uIcc_of_le hab]))
    simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using hh
  · have hh := key hba (fun u hu => hsegment u (by rwa [uIcc_of_ge hba]))
    rw [riemannianEDistOf_comm] at hh
    simpa only [abs_of_nonneg (sub_nonneg.mpr hba)] using hh

theorem collar_axial_edist_le (C : CylinderReference)
    (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder M ∞)
    {U : Set Cylinder} {times : Set ℝ}
    {order : ℕ} {eps R : ℝ} {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    (cmp : Metric.Comparison.MetricComparisonOn h g F U times order eps) (hmetric : h 0 = C.metric 0)
    (heps : 0 ≤ eps) (hzero : 0 ∈ times) (hsource : U ⊆ F.source)
    (hslab : Set.univ ×ˢ Set.Icc (-R) R ⊆ U) (p : Sphere 2) {k : ℝ}
    (hk : k ∈ Set.Icc (-R) R) :
    riemannianEDistOf (g 0) (F (p, k)) (F (p, 0)) ≤
      ENNReal.ofReal (Real.sqrt (1 + eps) * |k|) := by
  have hR : 0 ≤ R := by linarith [hk.1, hk.2]
  have hsegment : ∀ u ∈ uIcc k 0, (p, u) ∈ U := by
    intro u hu
    exact hslab ⟨mem_univ p,
      ⟨(le_min hk.1 (neg_nonpos.mpr hR)).trans hu.1,
        hu.2.trans (max_le hk.2 hR)⟩⟩
  simpa only [sub_zero] using
    (collar_axial_segment_edist_le C g F cmp hmetric heps hzero hsource p hsegment)

theorem collar_crossing_length_lower (C : CylinderReference)
    (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder M ∞)
    {U : Set Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder}
    (cmp : Metric.Comparison.MetricComparisonOn h g F U times order eps) (hmetric : h 0 = C.metric 0)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hzero : 0 ∈ times)
    (hsource : U ⊆ F.source) {gamma : ℝ → Cylinder} {a b : ℝ} (hab : a ≤ b)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) CylinderModel 1 gamma (Icc a b))
    (hU : ∀ s ∈ Icc a b, gamma s ∈ U) :
    ENNReal.ofReal (Real.sqrt (1 - eps) * |(gamma a).2 - (gamma b).2|) ≤
      metricPathELength (g 0) ((F : Cylinder → M) ∘ gamma) a b := by
  have _ : eps ≤ 1 := heps1
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact (mul_le_mul' le_rfl ((C.height_edist_le (gamma a) (gamma b)).trans
    (edistOf_le_metricPathELength (C.metric 0) hab hgamma))).trans
      (DifferentialGeometry.Geometry.Metric.Collar.collar_pathELength_bounds
        C g F cmp hmetric heps hzero hsource hgamma hU).1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem pathELength_add_metricPathELength (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
    (gamma : ℝ → M) {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    metricPathELength g gamma a s + metricPathELength g gamma s b =
      metricPathELength g gamma a b := by
  let : RiemannianBundle (fun x : M => TangentSpace Topology.Manifold.ThreeSpaceModel x) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_add has hsb

theorem _root_.DifferentialGeometry.Geometry.Neck.collar_return_length_lower (C : Geometry.Neck.CylinderReference)
    (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (F : PartialDiffeomorph Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Geometry.Neck.Cylinder M ∞)
    {U : Set Geometry.Neck.Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric Geometry.Neck.CylinderModel Geometry.Neck.Cylinder}
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn h g F U times order eps) (hmetric : h 0 = C.metric 0)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hzero : 0 ∈ times)
    (hsource : U ⊆ F.source) {gamma : ℝ → Geometry.Neck.Cylinder}
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) Geometry.Neck.CylinderModel 1 gamma (Icc (0 : ℝ) 1))
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ U)
    (hstart : (gamma 0).2 = 0) (hend : (gamma 1).2 = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (2 * Real.sqrt (1 - eps) * |(gamma s).2|) ≤
      metricPathELength (g 0) ((F : Geometry.Neck.Cylinder → M) ∘ gamma) 0 1 := by
  have hleft := Geometry.Neck.collar_crossing_length_lower C g F cmp hmetric heps heps1 hzero hsource hs.1
    (hgamma.mono (Icc_subset_Icc le_rfl hs.2))
    (fun t ht => hU t ⟨ht.1, ht.2.trans hs.2⟩)
  have hright := Geometry.Neck.collar_crossing_length_lower C g F cmp hmetric heps heps1 hzero hsource hs.2
    (hgamma.mono (Icc_subset_Icc hs.1 le_rfl))
    (fun t ht => hU t ⟨hs.1.trans ht.1, ht.2⟩)
  simp only [hstart, zero_sub, abs_neg] at hleft
  simp only [hend, sub_zero] at hright
  calc
    _ = ENNReal.ofReal (Real.sqrt (1 - eps) * |(gamma s).2|) +
        ENNReal.ofReal (Real.sqrt (1 - eps) * |(gamma s).2|) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
      congr 1
      ring
    _ ≤ _ := add_le_add hleft hright
    _ = _ := pathELength_add_metricPathELength (g 0) _ hs.1 hs.2

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_fixed_collar_shortening_constants :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (C : Geometry.Neck.CylinderReference) (h : ℝ → SmoothRiemannianMetric Geometry.Neck.CylinderModel Geometry.Neck.Cylinder)
      (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
      (F : PartialDiffeomorph Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Geometry.Neck.Cylinder M ∞)
      (U : Set Geometry.Neck.Cylinder) (times : Set ℝ) (order : ℕ) (eps : ℝ),
      Geometry.Metric.Comparison.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 →
      0 ≤ eps → eps ≤ 1 / 2 → 0 ∈ times → U ⊆ F.source →
      (∀ y : Sphere 2, (y, 0) ∈ U) → ∀ (gamma : ℝ → Geometry.Neck.Cylinder),
      ContMDiffOn 𝓘(ℝ, ℝ) Geometry.Neck.CylinderModel 1 gamma (Icc (0 : ℝ) 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ U) →
      (gamma 0).2 = 0 → (gamma 1).2 = 0 →
      (∃ s ∈ Icc (0 : ℝ) 1, H₀ ≤ |(gamma s).2|) →
      ∃ shortcut : ℝ → M,
        shortcut 0 = F (gamma 0) ∧ shortcut 1 = F (gamma 1) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel 1 shortcut (Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, shortcut s ∈ F '' (univ ×ˢ ({0} : Set ℝ))) ∧
        metricPathELength (g 0) shortcut 0 1 + ENNReal.ofReal (1 / 2 : ℝ) <
          metricPathELength (g 0) ((F : Geometry.Neck.Cylinder → M) ∘ gamma) 0 1 := by
  obtain ⟨D, hD, hshortcuts⟩ := DifferentialGeometry.Geometry.Metric.Collar.exists_uniform_transverse_shortcuts (M := M)
  refine ⟨D + 1, by linarith, ?_⟩
  intro C h g F U times order eps cmp hmetric heps hepsHalf hzero hsource hlevel
    gamma hgamma hU hstart hend hvisit
  obtain ⟨s, hs, hdepth⟩ := hvisit
  have heps1 : eps ≤ 1 := by linarith
  obtain ⟨shortcut, hx, hy, hC, hS, hlength⟩ :=
    hshortcuts C h g F U times order eps 0 cmp hmetric heps heps1 hzero hsource hlevel
      (gamma 0).1 (gamma 1).1
  have h₀ : ((gamma 0).1, (0 : ℝ)) = gamma 0 := Prod.ext rfl hstart.symm
  have h₁ : ((gamma 1).1, (0 : ℝ)) = gamma 1 := Prod.ext rfl hend.symm
  refine ⟨shortcut, h₀ ▸ hx, h₁ ▸ hy, hC, hS, ?_⟩
  have hc : (1 / 2 : ℝ) ≤ Real.sqrt (1 - eps) := by
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 - eps)
    nlinarith [Real.sqrt_nonneg (1 - eps)]
  have hcost : D + 1 ≤ 2 * Real.sqrt (1 - eps) * |(gamma s).2| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (abs_nonneg (gamma s).2)]
  calc
    _ ≤ ENNReal.ofReal D + ENNReal.ofReal (1 / 2 : ℝ) := add_le_add hlength le_rfl
    _ = ENNReal.ofReal (D + 1 / 2) := (ENNReal.ofReal_add hD.le (by norm_num)).symm
    _ < ENNReal.ofReal (D + 1) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (1 - eps) * |(gamma s).2|) :=
      ENNReal.ofReal_le_ofReal hcost
    _ ≤ _ := DifferentialGeometry.Geometry.Neck.collar_return_length_lower C g F cmp hmetric heps heps1 hzero hsource hgamma hU hstart hend hs

end DifferentialGeometry.Geometry.Neck

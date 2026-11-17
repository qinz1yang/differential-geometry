module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import DifferentialGeometry.Analysis.ODE.AreaUpperBarrierMajorant
public import DifferentialGeometry.Geometry.Measure.Area.Positivity
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskAreaTwoParameterDerivative
public import DifferentialGeometry.Geometry.Measure.Area.Pullback
public import DifferentialGeometry.Analysis.Integration.ParametricIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter MeasureTheory Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold Convolution

namespace DifferentialGeometry.Geometry

theorem contDiffOn_setIntegral_closedBall {ρ : ℝ × ℂ → ℝ} {V : Set ℝ} {W : Set ℂ}
    (hV : IsOpen V) (hW : IsOpen W) (hBW : Metric.closedBall (0 : ℂ) 1 ⊆ W)
    (hρ : ContDiffOn ℝ ∞ ρ (V ×ˢ W)) :
    ContDiffOn ℝ ∞ (fun t : ℝ => ∫ z in Metric.closedBall (0 : ℂ) 1, ρ (t, z)) V := by
  simpa only [Function.uncurry_apply_pair] using
    DifferentialGeometry.Analysis.contDiffOn_integral_of_contDiffOn
      (rho := fun t z => ρ (t, z)) hV hW (isCompact_closedBall (0 : ℂ) 1) hBW hρ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

omit [CompactSpace M] in
theorem SmoothDiskExtension.exists_contDiffOn_area_two_parameter
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hT₀ : t₀ ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hinj : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)) :
    ∃ V : Set ℝ, IsOpen V ∧ t₀ ∈ V ∧
      ContDiffOn ℝ ∞ (fun t => riemannianDiskArea (G t)
        ((⟨Φ t, (Φ t).contMDiff.continuous⟩ : C(M, M)).comp u)) V := by
  obtain ⟨heq, s, hs, hDs, hU⟩ := hu
  have hu' : SmoothDiskExtension (E := E) u U := ⟨heq, s, hs, hDs, hU⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hT.mem_nhds hT₀) ht₀)
  have hi : t₀ ∈ Ioo (t₀ - r) (t₀ + r) := ⟨sub_lt_self t₀ hr, lt_add_of_pos_right t₀ hr⟩
  let D' := RealTimeInterval.openInterval (t₀ - r) (t₀ + r) t₀ hi
  have hsub : D'.carrier ⊆ T ∩ D.regular := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change t₀ - r < t ∧ t < t₀ + r at ht
    constructor <;> linarith [ht.1, ht.2]
  let H : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M := fun t => Diffeomorph.pullbackMetric (G t) (Φ t)
  have hH : MetricFamilySmoothOn D' H :=
    metricFamilySmoothOn_parameterPullback hG hT hΦ D' rfl hsub
  have hH₀ : H t₀ = G t₀ := by
    simp only [H, hΦ₀, Diffeomorph.pullbackMetric_refl]
  have hpair (v w : ℂ) :=
    contDiffOn_metricFamilyDiskPairing hH D'.regular_isOpen subset_rfl hs hU v w
  let P : ℂ → ℂ → ℝ × ℂ → ℝ := fun v w q =>
    (H q.1).inner (U q.2) (diskMapPartial U q.2 v) (diskMapPartial U q.2 w)
  let det : ℝ × ℂ → ℝ := fun q => P 1 1 q * P Complex.I Complex.I q - P 1 Complex.I q ^ 2
  have hdet : ContDiffOn ℝ ∞ det (D'.regular ×ˢ s) :=
    ((hpair 1 1).mul (hpair Complex.I Complex.I)).sub ((hpair 1 Complex.I).pow 2)
  have hρ : ∀ q : ℝ × ℂ, riemannianAreaDensity (H q.1) U q.2 = Real.sqrt (det q) := fun q => rfl
  have hdetpos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < det (t₀, z) := by
    intro z hz
    have h := riemannianAreaDensity_pos_of_injective_mfderiv (H t₀) (hinj z hz)
    rw [hρ (t₀, z)] at h
    exact Real.sqrt_pos.mp h
  have hopen : IsOpen ((D'.regular ×ˢ s) ∩ det ⁻¹' Ioi 0) :=
    hdet.continuousOn.isOpen_inter_preimage (D'.regular_isOpen.prod hs) isOpen_Ioi
  have hsub2 : ({t₀} : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 ⊆
      (D'.regular ×ˢ s) ∩ det ⁻¹' Ioi 0 := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have ht' : t = t₀ := ht
    subst ht'
    exact ⟨⟨hi, hDs hz⟩, hdetpos z hz⟩
  obtain ⟨V, W, hV, hW, hV₀, hBW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) 1) hopen hsub2
  have hρsm : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => Real.sqrt (det q)) (V ×ˢ W) := by
    refine (hdet.mono (fun q hq => (hVW hq).1)).sqrt (fun q hq => (hVW hq).2.ne')
  have hint := contDiffOn_setIntegral_closedBall hV hW hBW hρsm
  have hV₀' : t₀ ∈ V := hV₀ rfl
  refine ⟨V, hV, hV₀', hint.congr ?_⟩
  intro t _
  rw [← hu'.area_pullback (G t) (Φ t), riemannianDiskArea_eq_of_extension _ u U heq, riemannianArea]
  rfl

theorem SmoothDiskExtension.hasLocalSmoothUpperBarrier_of_area_two_parameter
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hT₀ : t₀ ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z)
    (hharm : ∀ z ∈ Metric.ball 0 1, diskMapTension (G t₀) U z = 0)
    (hinj : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z))
    {A : ℝ → ℝ} {S : Set ℝ}
    (hdom : ∀ᶠ s in 𝓝 t₀, s ∈ S → A s ≤ riemannianDiskArea (G s)
      ((⟨Φ s, (Φ s).contMDiff.continuous⟩ : C(M, M)).comp u))
    (hmin : A t₀ = riemannianDiskArea (G t₀) u) {b : ℝ}
    (hb : (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) -
      (∫ θ in -Real.pi..Real.pi,
        (G t₀).inner (U (circleMap 0 1 θ))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U (circleMap 0 1 θ))) t₀ 1)
          (diskMapInwardConormal (G t₀) U (circleMap 0 1 θ)) *
            Real.sqrt (diskMapConformalCoefficient (G t₀) U (circleMap 0 1 θ))) < b) :
    DifferentialGeometry.Analysis.hasLocalSmoothUpperBarrier A S t₀ b := by
  obtain ⟨V, hV, hV₀, hsm⟩ := hu.exists_contDiffOn_area_two_parameter hG ht₀ hT hT₀ hΦ hΦ₀ hinj
  have hd := (hu.hasDerivAt_area_two_parameter hG ht₀ hT hT₀ hΦ hΦ₀ hconf hharm).2.2
  obtain ⟨O, hOsub, hO, hO₀⟩ := _root_.mem_nhds_iff.mp hdom
  have hcomp : (⟨Φ t₀, (Φ t₀).contMDiff.continuous⟩ : C(M, M)).comp u = u := by
    ext z
    simp [hΦ₀]
  refine DifferentialGeometry.Analysis.hasLocalSmoothUpperBarrier_of_smooth_majorant
    (hV.inter hO) ⟨hV₀, hO₀⟩ (hsm.mono inter_subset_left) ?_ ?_ hd hb
  · rw [hmin, hcomp]
  · intro s hs
    exact hOsub hs.1.2 hs.2

theorem SmoothDiskExtension.exists_c1_barrier_of_area_two_parameter
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hT₀ : t₀ ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z)
    (hharm : ∀ z ∈ Metric.ball 0 1, diskMapTension (G t₀) U z = 0)
    {A : ℝ → ℝ} {S : Set ℝ}
    (hdom : ∀ᶠ s in 𝓝 t₀, s ∈ S → A s ≤ riemannianDiskArea (G s)
      ((⟨Φ s, (Φ s).contMDiff.continuous⟩ : C(M, M)).comp u))
    (hmin : A t₀ = riemannianDiskArea (G t₀) u) {b : ℝ}
    (hb : (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) -
      (∫ θ in -Real.pi..Real.pi,
        (G t₀).inner (U (circleMap 0 1 θ))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U (circleMap 0 1 θ))) t₀ 1)
          (diskMapInwardConormal (G t₀) U (circleMap 0 1 θ)) *
            Real.sqrt (diskMapConformalCoefficient (G t₀) U (circleMap 0 1 θ))) < b) :
    ∃ (V : Set ℝ) (F : ℝ → ℝ) (d : ℝ), IsOpen V ∧ t₀ ∈ V ∧ HasDerivAt F d t₀ ∧
      F t₀ = A t₀ ∧ (∀ s ∈ V ∩ S, A s ≤ F s) ∧ d < b := by
  have hd := (hu.hasDerivAt_area_two_parameter hG ht₀ hT hT₀ hΦ hΦ₀ hconf hharm).2.2
  obtain ⟨O, hOsub, hO, hO₀⟩ := _root_.mem_nhds_iff.mp hdom
  have hcomp : (⟨Φ t₀, (Φ t₀).contMDiff.continuous⟩ : C(M, M)).comp u = u := by
    ext z
    simp [hΦ₀]
  refine ⟨O, fun t => riemannianDiskArea (G t)
    ((⟨Φ t, (Φ t).contMDiff.continuous⟩ : C(M, M)).comp u), _, hO, hO₀, hd, ?_, ?_, hb⟩
  · beta_reduce
    rw [hmin, hcomp]
  · intro s hs
    exact hOsub hs.1 hs.2

section Cross

variable {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem SmoothDiskExtension.area_comp_pullbackMetricCross
    (Ψ : A ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Q) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {w : C(closedDisk, A)} {W : ℂ → A} (hw : SmoothDiskExtension (E := E) w W) :
    riemannianDiskArea g ((⟨Ψ, Ψ.contMDiff.continuous⟩ : C(A, Q)).comp w) =
      riemannianDiskArea (Diffeomorph.pullbackMetricCross g Ψ) w := by
  exact riemannianDiskArea_comp_of_pairing Ψ Ψ.contMDiff
    (Diffeomorph.pullbackMetricCross g Ψ) g
    (fun p v u => Diffeomorph.pullbackMetricCross_inner g Ψ p v u) hw

omit [FiniteDimensional ℝ E] [T2Space A] in
theorem SmoothDiskExtension.area_transport_map
    (ι : A → Q) (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) A) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (hGι : ∀ (p : A) (v w : TangentSpace 𝓘(ℝ, E) p), G.inner p v w =
      g.inner (ι p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ι p w))
    (Φ : A ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ A) {u : C(closedDisk, A)} {U : ℂ → A}
    (hu : SmoothDiskExtension (E := E) u U) (v : C(closedDisk, Q))
    (hv : ∀ z, v z = ι (Φ (u z))) :
    riemannianDiskArea g v =
      riemannianDiskArea G ((⟨Φ, Φ.contMDiff.continuous⟩ : C(A, A)).comp u) := by
  have hw : SmoothDiskExtension (E := E) ((⟨Φ, Φ.contMDiff.continuous⟩ : C(A, A)).comp u)
      (⇑Φ ∘ U) := hu.comp (⟨Φ, Φ.contMDiff.continuous⟩ : C(A, A)) Φ.contMDiff
  have hveq : v = (⟨ι, hι.continuous⟩ : C(A, Q)).comp
      ((⟨Φ, Φ.contMDiff.continuous⟩ : C(A, A)).comp u) := by
    ext z
    exact hv z
  rw [hveq]
  exact riemannianDiskArea_comp_of_pairing ι hι G g hGι hw

end Cross

end DifferentialGeometry.Geometry

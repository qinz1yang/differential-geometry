module

public import DifferentialGeometry.Geometry.MinimalSurface.Variation.MorreyAreaVariation
public import DifferentialGeometry.Geometry.Curvature.IntegralNegTraceRicci
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MorreyAreaComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MorreyAreaBarrier
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConformalDiskNonconstant
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PositiveTrace
public import DifferentialGeometry.Geometry.Neck.NeckBandEstimates
public import DifferentialGeometry.Geometry.Metric.Conformal.PositiveDomain

public section

set_option autoImplicit false
noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [CompactSpace N] [T2Space N]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open TopologicalSpace DifferentialGeometry.Geometry

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ' : ℝ → ℝ}

theorem exists_morreyAreaS_barrier_of_confined_morrey_disk
    (H : AnalyticSurgeryProfile F δ')
    (W : (t : ℝ) → Set (postStage F.observation t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage F.observation t).Carrier)
    {t₀ : ℝ} (ht₀ : T ≤ t₀) (ht0 : 0 ≤ t₀)
    {I : Set ℝ} (hI : IsOpen I) (ht₀I : t₀ ∈ I)
    {Gw : ℝ → SmoothRiemannianMetric (𝓡 3) (postStage F.observation t₀).Carrier}
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D Gw) (hD : D.regular ∈ 𝓝 t₀)
    (hG₀ : Gw t₀ = postMetric F.observation t₀)
    {Φ : ℝ → (postStage F.observation t₀).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (postStage F.observation t₀).Carrier}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × (postStage F.observation t₀).Carrier => Φ p.1 p.2) (I ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl (𝓡 3) (postStage F.observation t₀).Carrier ∞)
    (hι : ∀ t ∈ I, ∀ ht : T ≤ t,
      ∃ ι : (postStage F.observation t₀).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (postStage F.observation t).Carrier,
        Gw t = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (postMetric F.observation t) ι ∧
        (∀ θ, ι (Φ t (γ t₀ ht₀ θ)) = γ t ht θ) ∧
        MapsTo (fun p => ι (Φ t p)) (W t₀) (W t))
    (hder : ∀ (x : (postStage F.observation t₀).Carrier) (X Y : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun r : ℝ => (Gw r).inner x X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Gw t₀) x X Y) t₀)
    (a : ℝ) (ha : 0 < a) (ρ : (postStage F.observation t₀).Carrier → ℝ)
    (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) (hW : W t₀ = {x | ρ x ≤ 0}) :
    let U : Opens (postStage F.observation t₀).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t₀).Carrier → ℝ := fun x => Metric.smoothCutoff a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (Metric.cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t₀).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (Metric.smoothCutoff_pos_iff ha (ρ x)).symm
    let G := Metric.canonicalPositiveDomainMetric (postMetric F.observation t₀) hδ U hU
    let ι : C(U, (postStage F.observation t₀).Carrier) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      ι.comp γU = γ t₀ ht₀ →
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      range (ι.comp q) ⊆ W t₀ →
      (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
        G.inner y = ((postMetric F.observation t₀).restrictOpen U).inner y ∧
          Metric.barrier a (ρ (y : (postStage F.observation t₀).Carrier)) =
            ρ (y : (postStage F.observation t₀).Carrier)) →
      (∀ (v : C(closedDisk, U)) (Q : ℂ → U) (φ : ℝ → ℝ),
        (v = q ∨ v = q.comp ⟨diskReflection, diskReflection.continuous⟩) →
        SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) v Q → ContDiff ℝ ∞ φ →
        Monotone φ → (∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ + 1) →
        (Subtype.val ∘ Q) ∘ circleMap 0 1 =
          (fun s : ℝ => ((γU (s : loopCircle) : U) : (postStage F.observation t₀).Carrier)) ∘ φ →
        (∫ θ in -Real.pi..Real.pi,
            diskMapTraceBoundaryDensity (postMetric F.observation t₀) (Subtype.val ∘ Q)
              (fun s : ℝ => ((γU (s : loopCircle) : U) : (postStage F.observation t₀).Carrier))
              φ θ) -
          (∫ θ in -Real.pi..Real.pi,
            (Gw t₀).inner ((Subtype.val ∘ Q) (circleMap 0 1 θ))
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
                (fun r => Φ r ((Subtype.val ∘ Q) (circleMap 0 1 θ))) t₀ 1)
              (diskMapInwardConormal (Gw t₀) (Subtype.val ∘ Q) (circleMap 0 1 θ)) *
                Real.sqrt (diskMapConformalCoefficient (Gw t₀) (Subtype.val ∘ Q)
                  (circleMap 0 1 θ))) < Real.pi) →
      ∃ (V : Set ℝ) (B : ℝ → ℝ) (d : ℝ), IsOpen V ∧ t₀ ∈ V ∧ HasDerivAt B d t₀ ∧
        B t₀ = morreyAreaS F.observation W T γ t₀ ∧
        (∀ s ∈ V ∩ Ici T, morreyAreaS F.observation W T γ s ≤ B s) ∧
        d < 3 * morreyAreaS F.observation W T γ t₀ / (4 * (t₀ + H.scalarShift)) - Real.pi := by
  intro U δ hδ hU G ι γU q hγγ hsm hMor hrange hloc hbdry
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hloc' : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
      G.inner y = ((Gw t₀).restrictOpen U).inner y := by
    intro z
    rw [hG₀]
    exact (hloc z).mono fun y hy => hy.1
  have hR : ∀ w : closedDisk, -3 / (2 * (t₀ + H.scalarShift)) ≤
      metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Gw t₀)
        ((q w : U) : (postStage F.observation t₀).Carrier) := by
    intro w
    rw [hG₀]
    exact H.scalar_lower t₀ ht0 _
  have hderiv : ∀ w : closedDisk, ∀ X Y : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun r : ℝ => (Gw r).inner ((q w : U) : (postStage F.observation t₀).Carrier) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Gw t₀)
          ((q w : U) : (postStage F.observation t₀).Carrier) X Y) t₀ :=
    fun w X Y => hder _ X Y
  obtain ⟨v, Q, φ, hv, -, hext, hφ, hm, hdeg, htr, hA, hAq, hweak, hvq, hextA, hconfA, hharmA,
      hbound⟩ :=
    IsMorreyDisk.exists_ambient_window_bound (E := EuclideanSpace ℝ (Fin 3)) hdim U G Gw
      (t := t₀) (c := H.scalarShift) hsm hMor hloc' hderiv hR
  have hut : DiskWeakJordanTrace (γ t₀ ht₀) (ι.comp v) :=
    DiskWeakJordanTrace.map (φ := Subtype.val)
      (fun θ => congrArg (fun f : freeLoop (postStage F.observation t₀).Carrier => f θ) hγγ)
      (fun _ => rfl) hweak
  have huW : range (ι.comp v) ⊆ W t₀ := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w', hw'⟩ := hvq z
    exact hrange ⟨w', by simp only [ContinuousMap.comp_apply, ι, hw']⟩
  rw [hG₀] at hA hAq
  have hmin : morreyAreaS F.observation W T γ t₀ =
      riemannianDiskArea (postMetric F.observation t₀) (ι.comp v) := by
    rw [morreyAreaS_eq_area F.observation W T γ t₀ ht₀ a ha ρ hρ hW γU q hγγ hsm hMor
      hrange]
    exact hAq.trans hA.symm
  have hAreaEq : morreyAreaS F.observation W T γ t₀ = riemannianDiskArea G q := by
    rw [hmin]
    exact hA
  have hβ := hbdry v Q φ hv hext hφ hm hdeg htr
  refine morreyAreaS_barrier_of_window F.observation W T γ ht₀ H.scalarShift _ hI ht₀I hG hD
    hG₀ hΦ hΦ₀ hι hextA hut huW hconfA hharmA hmin ?_ hβ
  rw [hG₀] at hbound
  rw [hAreaEq]
  linarith [hbound]

theorem exists_morreyAreaS_barrier_of_confined_morrey_disk_of_boundary_inequality_without_degree
    (H : AnalyticSurgeryProfile F δ')
    (W : (t : ℝ) → Set (postStage F.observation t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage F.observation t).Carrier)
    {t₀ : ℝ} (ht₀ : T ≤ t₀) (ht0 : 0 ≤ t₀)
    {I : Set ℝ} (hI : IsOpen I) (ht₀I : t₀ ∈ I)
    {Gw : ℝ → SmoothRiemannianMetric (𝓡 3) (postStage F.observation t₀).Carrier}
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D Gw) (hD : D.regular ∈ 𝓝 t₀)
    (hG₀ : Gw t₀ = postMetric F.observation t₀)
    {Φ : ℝ → (postStage F.observation t₀).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (postStage F.observation t₀).Carrier}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × (postStage F.observation t₀).Carrier => Φ p.1 p.2) (I ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl (𝓡 3) (postStage F.observation t₀).Carrier ∞)
    (hι : ∀ t ∈ I, ∀ ht : T ≤ t,
      ∃ ι : (postStage F.observation t₀).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (postStage F.observation t).Carrier,
        Gw t = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (postMetric F.observation t) ι ∧
        (∀ θ, ι (Φ t (γ t₀ ht₀ θ)) = γ t ht θ) ∧
        MapsTo (fun p => ι (Φ t p)) (W t₀) (W t))
    (hder : ∀ (x : (postStage F.observation t₀).Carrier) (X Y : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun r : ℝ => (Gw r).inner x X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Gw t₀) x X Y) t₀)
    (a : ℝ) (ha : 0 < a) (ρ : (postStage F.observation t₀).Carrier → ℝ)
    (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) (hW : W t₀ = {x | ρ x ≤ 0}) :
    let U : Opens (postStage F.observation t₀).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t₀).Carrier → ℝ := fun x => Metric.smoothCutoff a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (Metric.cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t₀).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (Metric.smoothCutoff_pos_iff ha (ρ x)).symm
    let G := Metric.canonicalPositiveDomainMetric (postMetric F.observation t₀) hδ U hU
    let ι : C(U, (postStage F.observation t₀).Carrier) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      ι.comp γU = γ t₀ ht₀ →
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      range (ι.comp q) ⊆ W t₀ →
      (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
        G.inner y = ((postMetric F.observation t₀).restrictOpen U).inner y ∧
          Metric.barrier a (ρ (y : (postStage F.observation t₀).Carrier)) =
            ρ (y : (postStage F.observation t₀).Carrier)) →
      (∀ (v : C(closedDisk, U)) (Q : ℂ → U) (φ : ℝ → ℝ),
        (v = q ∨ v = q.comp ⟨diskReflection, diskReflection.continuous⟩) →
        SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) v Q → ContDiff ℝ ∞ φ →
        Monotone φ →
        (Subtype.val ∘ Q) ∘ circleMap 0 1 =
          (fun s : ℝ => ((γU (s : loopCircle) : U) : (postStage F.observation t₀).Carrier)) ∘ φ →
        (∫ θ in -Real.pi..Real.pi,
            diskMapTraceBoundaryDensity (postMetric F.observation t₀) (Subtype.val ∘ Q)
              (fun s : ℝ => ((γU (s : loopCircle) : U) : (postStage F.observation t₀).Carrier))
              φ θ) -
          (∫ θ in -Real.pi..Real.pi,
            (Gw t₀).inner ((Subtype.val ∘ Q) (circleMap 0 1 θ))
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
                (fun r => Φ r ((Subtype.val ∘ Q) (circleMap 0 1 θ))) t₀ 1)
              (diskMapInwardConormal (Gw t₀) (Subtype.val ∘ Q) (circleMap 0 1 θ)) *
                Real.sqrt (diskMapConformalCoefficient (Gw t₀) (Subtype.val ∘ Q)
                  (circleMap 0 1 θ))) < Real.pi) →
      ∃ (V : Set ℝ) (B : ℝ → ℝ) (d : ℝ), IsOpen V ∧ t₀ ∈ V ∧ HasDerivAt B d t₀ ∧
        B t₀ = morreyAreaS F.observation W T γ t₀ ∧
        (∀ s ∈ V ∩ Ici T, morreyAreaS F.observation W T γ s ≤ B s) ∧
        d < 3 * morreyAreaS F.observation W T γ t₀ / (4 * (t₀ + H.scalarShift)) - Real.pi := by
  intro U δ hδ hU G ι γU q hγγ hsm hMor hrange hloc hbdry
  exact exists_morreyAreaS_barrier_of_confined_morrey_disk H W T γ ht₀ ht0 hI ht₀I hG hD hG₀ hΦ hΦ₀
    hι hder a ha ρ hρ hW γU q hγγ hsm hMor hrange hloc
    (fun v Q φ hv hext hφ hm _ htr => hbdry v Q φ hv hext hφ hm htr)

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Measure.Area.AreaBridge
public import DifferentialGeometry.Geometry.Measure.Area.ShortLoopFilling
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskAreaMetricVariation
public import DifferentialGeometry.Topology.Homotopy.ShortFamilyContraction
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.RicciFlow.Extinction.Width
open DifferentialGeometry.RicciFlow.Surgery.Topology

abbrev constantContractibleLoops (Q : Type*) [TopologicalSpace Q] :
    C(Q, ContractibleContinuousLoop Q) :=
  ⟨fun q => ⟨constantLoops q, isContractibleLoop_constant q⟩,
    constantLoops.continuous.subtype_mk _⟩

private theorem edist_proj_le (x y : ℝ) :
    edist ((x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) ((y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) ≤ edist x y := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
  exact ENNReal.ofReal_le_ofReal QuotientAddGroup.norm_mk_le_norm

private theorem loopLength_eq_riemannianCurveLength_real
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
    [T2Space Q'] [CompactSpace Q']
    (g : SmoothRiemannianMetric 𝓘(ℝ, E') Q') (γ : ContinuousFreeLoop Q')
    (hlip : IsLipschitzLoop g γ) :
    loopLength g γ = riemannianCurveLength g (loopLift γ) 0 1 := by
  have hb : ∀ x y : ℝ, riemannianEDistOf g (loopLift γ x) (loopLift γ y) ≤
      ((hlip.choose : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    have h := hlip.choose_spec (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)
    simp only [loopLift] at h ⊢
    exact h.trans (mul_le_mul' le_rfl (_root_.DifferentialGeometry.Geometry.edist_proj_le x y))
  rw [riemannianCurveLength_eq_integral g hb 0 1]
  simp only [loopLength, riemannianCurveSpeed, loopVelocity, loopLift]

private theorem riemannianCurveLength_pullbackMetricCross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (γ : ℝ → A) (a b : ℝ) :
    DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength (Diffeomorph.pullbackMetricCross g Ψ) γ a b =
      DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength g (fun t => Ψ (γ t)) a b := by
  unfold DifferentialGeometry.RicciFlow.Surgery.Topology.riemannianCurveLength
  refine congrArg sSup (congrArg Set.range (funext fun p => ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]

private theorem loopLength_pullbackMetricCross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [I.Boundaryless] [T2Space Q] [CompactSpace Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
    [T2Space A] [CompactSpace A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (γ : ContinuousFreeLoop A)
    (hlip : IsLipschitzLoop (Diffeomorph.pullbackMetricCross g Ψ) γ)
    (hlip' : IsLipschitzLoop g ((⟨Ψ, Ψ.continuous⟩ : C(A, Q)).comp γ)) :
    loopLength (Diffeomorph.pullbackMetricCross g Ψ) γ =
      loopLength g ((⟨Ψ, Ψ.continuous⟩ : C(A, Q)).comp γ) := by
  have h₁ := loopLength_eq_riemannianCurveLength (Diffeomorph.pullbackMetricCross g Ψ) γ hlip
  have h₂ := loopLength_eq_riemannianCurveLength g ((⟨Ψ, Ψ.continuous⟩ : C(A, Q)).comp γ) hlip'
  rw [riemannianCurveLength_pullbackMetricCross g Ψ (loopLift γ) 0 1] at h₁
  exact ENNReal.ofReal_eq_ofReal_iff (loopLength_nonneg _ _) (loopLength_nonneg _ _) |>.mp
    (h₁.trans h₂.symm)

private theorem riemannianDiskArea_pullbackMetricCross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (u : Disk → A) :
    riemannianDiskArea (Diffeomorph.pullbackMetricCross g Ψ) u =
      riemannianDiskArea g (fun z => Ψ (u z)) := by
  rw [riemannianDiskArea, riemannianDiskArea]
  refine integral_congr_ae ?_
  filter_upwards [ae_disk_interior] with z hz
  rw [riemannianAreaDensity_pullbackMetricCross g Ψ]
  refine riemannianAreaDensity_congr g ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  simp only [Geometry.diskExtension, Function.comp_apply]

private theorem diskArea_pullbackDiffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (u : Disk → A) :
    diskArea (Diffeomorph.pullbackMetricCross g Ψ) u = diskArea g (fun z => Ψ (u z)) := by
  rw [diskArea_eq_riemannianDiskArea, diskArea_eq_riemannianDiskArea,
    riemannianDiskArea_pullbackMetricCross]

private theorem short_loop_disk_bridge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [I.Boundaryless] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    (g : SmoothRiemannianMetric I Q) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 ≤ K ∧
      ∀ (γ : ContinuousFreeLoop Q), IsLipschitzLoop g γ → loopLength g γ < σ →
        ∃ u : DiskCompetitor g γ, diskArea g u.1.map ≤ K * loopLength g γ ^ 2 := by
  classical
  let c : Topology.StandardModelCopy I Q E :=
    Topology.standardModelCopy (I := I) (M := Q) (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : TopologicalSpace c.Q := c.topos
  let _ : ChartedSpace E c.Q := c.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ c.Q := c.mfld
  let _ : T2Space c.Q := c.t2
  have _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  have _ : T3Space c.Q := inferInstance
  have _ : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  let Ψ : c.Q ≃ₘ⟮𝓘(ℝ, E), I⟯ Q := c.equiv.symm
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q := Diffeomorph.pullbackMetricCross g Ψ
  obtain ⟨σ₀, K₀, hσ₀, hK₀, hfill⟩ := exists_short_loop_filling_bound g'
  refine ⟨(σ₀ : ℝ), (K₀ : ℝ), hσ₀, K₀.coe_nonneg, ?_⟩
  intro γ hlip hshort
  let Φc : C(Q, c.Q) := ⟨c.equiv, c.equiv.continuous⟩
  let γ' : ContinuousFreeLoop c.Q := Φc.comp γ
  have hΨγ : ∀ θ, Ψ (γ' θ) = γ θ := by
    intro θ
    simp only [γ', Φc, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Ψ]
    exact c.equiv.symm_apply_apply (γ θ)
  have hLip' : ∀ x y, riemannianEDistOf g' (γ' x) (γ' y) ≤
      ((hlip.choose : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    have h := hlip.choose_spec x y
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
    rw [hΨγ x, hΨγ y]
    exact h
  have hlip' : IsLipschitzLoop g' γ' := ⟨hlip.choose, hLip'⟩
  have hγeq : (⟨Ψ, Ψ.continuous⟩ : C(c.Q, Q)).comp γ' = γ :=
    ContinuousMap.ext hΨγ
  have hlen : loopLength g' γ' = loopLength g γ := by
    rw [loopLength_pullbackMetricCross g Ψ γ' hlip' (hγeq ▸ hlip), hγeq]
  have hlen' : riemannianCurveLength g' (loopLift γ') 0 1 = loopLength g γ := by
    rw [← _root_.DifferentialGeometry.Geometry.loopLength_eq_riemannianCurveLength_real g' γ' hlip', hlen]
  have hshort' : riemannianCurveLength g' (loopLift γ') 0 1 < (σ₀ : ℝ) := by
    rw [hlen']; exact hshort
  obtain ⟨u, hu, huarea⟩ := hfill γ' hlip.choose hLip' hshort'
  have htr : ∀ θ, u (diskBoundary θ) = γ' θ := by
    intro θ
    exact congrFun (congrArg DFunLike.coe hu.1) θ
  obtain ⟨L, hL⟩ := hu.2
  refine ⟨⟨⟨⟨fun z => Ψ (u z), Ψ.continuous.comp u.continuous⟩, L, ?_⟩, ?_⟩, ?_⟩
  · intro z w
    have h := hL z w
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross] at h
    exact h
  · intro θ
    simp only [ContinuousMap.coe_mk]
    rw [htr θ]
    exact hΨγ θ
  · simp only [ContinuousMap.coe_mk]
    calc diskArea g (fun z => Ψ (u z))
        = diskArea g' u := (diskArea_pullbackDiffeo g Ψ u).symm
      _ = riemannianDiskArea g' u := diskArea_eq_riemannianDiskArea g' u
      _ ≤ (K₀ : ℝ) * riemannianCurveLength g' (loopLift γ') 0 1 ^ 2 := huarea
      _ = (K₀ : ℝ) * loopLength g γ ^ 2 := by rw [hlen']

theorem exists_short_loop_filling_and_long_nonconstant_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [I.Boundaryless] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    (g : SmoothRiemannianMetric I Q) :
    ∃ sigma K : ℝ, 0 < sigma ∧ 0 ≤ K ∧
      (∀ (γ : ContinuousFreeLoop Q), IsLipschitzLoop g γ → loopLength g γ < sigma →
        ∃ u : DiskCompetitor g γ, diskArea g u.1.map ≤ K * loopLength g γ ^ 2) ∧
      (∀ (ξ : FreeContractibleSphereClass Q),
        (∀ f : C(Sphere 2, Q), FreeHomotopyClass.mk ((constantContractibleLoops Q).comp f) ≠ ξ) →
        ∀ Γ : RegularRepresentative (I := I) ξ,
          ∀ ell : ℝ, 0 < ell → ell ≤ sigma →
            ∃ p : Sphere 2, ell ≤ loopLength g (Γ.1 p).1.toContinuousLoop) := by
  classical
  obtain ⟨sigma₁, K, hsigma₁, hK, hfill⟩ := short_loop_disk_bridge (I := I) (Q := Q) g
  obtain ⟨sigma₂, hsigma₂, hcontract⟩ :=
    exists_short_regularFamily_contracting_radius (I := I) (Q := Q) g
  obtain ⟨sigma₃, hsigma₃, _hnull⟩ :=
    exists_short_sphere_family_null_radius (I := I) (Q := Q) g
  let sigma := min sigma₁ (min sigma₂ sigma₃)
  have hsigma : 0 < sigma := lt_min hsigma₁ (lt_min hsigma₂ hsigma₃)
  refine ⟨sigma, K, hsigma, hK, ?_, ?_⟩
  · intro γ hlip hshort
    exact hfill γ hlip (hshort.trans_le (min_le_left _ _))
  · intro ξ hξ Γ ell hell hellsigma
    by_contra hnone
    have hellσ₂ : ell ≤ sigma₂ :=
      hellsigma.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hshort : ∀ k, loopLength g (Γ.1 k).1.toContinuousLoop < sigma₂ := by
      intro k
      exact (lt_of_not_ge (fun hk => hnone ⟨k, hk⟩)).trans_le hellσ₂
    obtain ⟨F, hzero, hone⟩ := hcontract Γ.1 hshort
    let i : C(ContractibleRegularLoop (I := I) (Q := Q), RegularLoop I Q) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    let f : C(Sphere 2, Q) := loopEvaluation.comp (regularLoopInclusion.comp (i.comp Γ.1))
    have hhom : ContinuousMap.Homotopic (contractibleRegularLoopInclusion.comp Γ.1)
        ((constantContractibleLoops Q).comp f) := by
      refine ⟨{
        toFun := fun p => contractibleRegularLoopInclusion (F p)
        continuous_toFun := contractibleRegularLoopInclusion.continuous.comp F.continuous
        map_zero_left := ?_
        map_one_left := ?_ }⟩
      · intro k
        exact congrArg contractibleRegularLoopInclusion (hzero k)
      · intro k
        have h := congrArg contractibleRegularLoopInclusion (hone k)
        convert! h using 1
    exact hξ f (((FreeHomotopyClass.mk_eq_mk_iff _ _).mpr hhom).symm.trans Γ.2)

end DifferentialGeometry.Geometry

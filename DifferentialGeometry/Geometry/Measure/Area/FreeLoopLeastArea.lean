module

public import DifferentialGeometry.Topology.Homotopy.ShortFamilyContraction
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea
public import DifferentialGeometry.Geometry.Measure.Area.LeastAreaHomeomorphism
public import DifferentialGeometry.Geometry.Measure.Area.ShortLoopFilling
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Measure.Area.LeastAreaMetric
public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLipschitz
public import DifferentialGeometry.Geometry.Measure.Area.RiemannianArea
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskAreaMetricVariation

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.LoopSpace

universe uK

open Bundle Manifold Set MeasureTheory Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Measure.Area

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

def competitorAreas (g : SmoothRiemannianMetric I Q) (γ : ContinuousFreeLoop Q) : Set ℝ :=
  Set.range (fun u : DiskCompetitor g γ => diskArea g u.1.map)

theorem competitorAreas_bddBelow (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) : BddBelow (competitorAreas g γ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact diskArea_nonneg g u.1.map

theorem competitorAreas_eq_empty_of_not_isContractibleLoop
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q)
    (hγ : ¬ DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop γ) : competitorAreas g γ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨u, rfl⟩
  apply hγ
  have htrace : DifferentialGeometry.Topology.diskTrace u.1.map = γ := by
    ext θ
    exact u.2 θ
  have h := DifferentialGeometry.Topology.diskTrace_nullhomotopic u.1.map
  rw [htrace] at h
  exact h

variable [finiteDimensionalE : FiniteDimensional ℝ E] [boundarylessI : I.Boundaryless]
  [t2Q : T2Space Q] [compactQ : CompactSpace Q]

theorem competitorAreas_nonempty (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    (competitorAreas g γ).Nonempty := by
  obtain ⟨u⟩ := rfs_disk_competitor_exists g γ hctr hlip
  exact ⟨diskArea g u.1.map, u, rfl⟩

def leastArea (g : SmoothRiemannianMetric I Q) (γ : ContinuousFreeLoop Q) : ℝ :=
  sInf (competitorAreas g γ)

theorem leastArea_nonneg (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    0 ≤ leastArea g γ := by
  apply le_csInf (competitorAreas_nonempty g γ hctr hlip)
  rintro _ ⟨u, rfl⟩
  exact diskArea_nonneg g u.1.map

omit finiteDimensionalE boundarylessI t2Q compactQ in
theorem leastArea_le_competitor (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q)
    (u : DiskCompetitor g γ) : leastArea g γ ≤ diskArea g u.1.map :=
  csInf_le (competitorAreas_bddBelow g γ) ⟨u, rfl⟩

theorem exists_competitor_area_lt (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : DiskCompetitor g γ, diskArea g u.1.map < leastArea g γ + ε := by
  obtain ⟨a, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt
    (competitorAreas_nonempty g γ hctr hlip)
    (show sInf (competitorAreas g γ) < leastArea g γ + ε by
      exact lt_add_of_pos_right _ hε)
  exact ⟨u, hu⟩

theorem leastArea_const (g : SmoothRiemannianMetric I Q) (q : Q) :
    leastArea g (constantLoops q) = 0 := by
  apply le_antisymm
  · exact (leastArea_le_competitor g (constantLoops q)
      (constantDiskCompetitor g q)).trans_eq (diskArea_const g q)
  · exact leastArea_nonneg _ _ (DifferentialGeometry.Topology.Homotopy.isContractibleLoop_constant q) (isLipschitzLoop_constant g q)

def regularLeastArea (g : SmoothRiemannianMetric I Q)
    (γ : ContractibleRegularLoop (I := I) (Q := Q)) : ℝ :=
  leastArea g γ.1.toContinuousLoop

theorem regularLeastArea_nonneg (g : SmoothRiemannianMetric I Q)
    (γ : ContractibleRegularLoop (I := I) (Q := Q)) : 0 ≤ regularLeastArea g γ :=
  leastArea_nonneg _ _ γ.2 (γ.1.isLipschitz g)

theorem leastArea_le_add_of_disk_attachment (g : SmoothRiemannianMetric I Q)
    (γ₀ γ₁ : ContinuousFreeLoop Q)
    (hctr₀ : IsContractibleLoop γ₀)
    (hlip₀ : IsLipschitzLoop g γ₀)
    (A : LipschitzAnnulus g)
    (hattach : ∀ u : DiskCompetitor g γ₀, ∃ v : DiskCompetitor g γ₁,
      diskArea g v.1.map = diskArea g u.1.map + annulusArea g A.map) :
    leastArea g γ₁ ≤ leastArea g γ₀ + annulusArea g A.map := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu⟩ := exists_competitor_area_lt g γ₀ hctr₀ hlip₀ hε
  obtain ⟨v, hv⟩ := hattach u
  have hvle := leastArea_le_competitor g γ₁ v
  rw [hv] at hvle
  linarith

section Pullback

variable {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [t2A : T2Space A]

omit boundarylessI t2Q compactQ in
private theorem riemannianAreaDensity_pullbackMetricCross (g : SmoothRiemannianMetric I Q)
    (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (U : ℂ → A) (z : ℂ) :
    Geometry.riemannianAreaDensity (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) U z =
      Geometry.riemannianAreaDensity g (fun w => Ψ (U w)) z := by
  by_cases hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z
  · have hd : mfderiv 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z =
        (mfderiv 𝓘(ℝ, E) I (Ψ : A → Q) (U z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :=
      mfderiv_comp z (Ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hU
    have hv (c : ℂ) : (mfderiv 𝓘(ℝ, E) I (Ψ : A → Q) (U z))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) c) =
        (mfderiv 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z) c := by
      rw [hd]
      rfl
    simp only [Geometry.riemannianAreaDensity, Geometry.tangentTwoJacobian,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hv]
  · have hU' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z := by
      intro h
      refine hU ?_
      have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => Ψ.symm (Ψ (U w))) z :=
        (Ψ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp z h
      have heq : (fun w => Ψ.symm (Ψ (U w))) = U :=
        funext fun w => Ψ.symm_apply_apply (U w)
      rwa [heq] at hcomp
    rw [Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU,
      Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU']

omit boundarylessI t2Q compactQ in
private theorem riemannianDiskArea_pullbackMetricCross (g : SmoothRiemannianMetric I Q)
    (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (u : Disk → A) :
    Geometry.riemannianDiskArea (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) u =
      Geometry.riemannianDiskArea g (fun z => Ψ (u z)) := by
  rw [Geometry.riemannianDiskArea, Geometry.riemannianDiskArea]
  refine integral_congr_ae ?_
  filter_upwards [Geometry.ae_disk_interior] with z hz
  rw [riemannianAreaDensity_pullbackMetricCross]
  refine Geometry.riemannianAreaDensity_congr g ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  simp only [Geometry.diskExtension, Function.comp_apply]

omit finiteDimensionalE t2Q t2A in
private theorem mem_spanningDiskCompetitors_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) A)
    (γ : C(DifferentialGeometry.Topology.loopCircle, A))
    (u : C(DifferentialGeometry.Topology.closedDisk, A)) :
    u ∈ Geometry.spanningDiskCompetitors g γ ↔
      (∀ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, u (diskBoundary θ) = γ θ) ∧
        ∃ L : ℝ≥0, ∀ z w : Disk,
          riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w := by
  rw [Geometry.spanningDiskCompetitors, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun θ => ?_, h.2⟩
    exact congrFun (congrArg DFunLike.coe h.1) θ
  · rintro ⟨h1, h2⟩
    refine ⟨ContinuousMap.ext fun θ => ?_, h2⟩
    exact h1 θ

end Pullback

omit finiteDimensionalE boundarylessI t2Q compactQ in
def toLipschitzContractible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    Geometry.lipschitzContractibleLoop g :=
  ⟨⟨γ, hctr⟩, hlip⟩

omit finiteDimensionalE boundarylessI t2Q compactQ in
theorem competitorAreas_eq_spanningDiskAreas
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    competitorAreas g γ = Geometry.spanningDiskAreas g (toLipschitzContractible g γ hctr hlip) := by
  ext a
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.1.map, ?_, (diskArea_eq_riemannianDiskArea g u.1.map).symm⟩
    rw [mem_spanningDiskCompetitors_iff]
    exact ⟨u.2, u.1.isLipschitz⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_spanningDiskCompetitors_iff] at hu
    exact ⟨⟨⟨u, hu.2⟩, hu.1⟩, diskArea_eq_riemannianDiskArea g u⟩

omit finiteDimensionalE boundarylessI t2Q compactQ in
theorem leastArea_eq_leastSpanningArea
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    leastArea g γ =
      Geometry.leastSpanningArea g (toLipschitzContractible g γ hctr hlip) := by
  rw [leastArea, Geometry.leastSpanningArea,
    competitorAreas_eq_spanningDiskAreas g γ hctr hlip]

abbrev standardModelLoop (c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E)
    (g : SmoothRiemannianMetric I Q) (γ : ContinuousFreeLoop Q)
    (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    Geometry.lipschitzContractibleLoop (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm) :=
  ⟨⟨DifferentialGeometry.Topology.Homotopy.LoopModel.loopPostcompose (⟨c.equiv, c.equiv.continuous⟩ : C(Q, c.Q)) γ,
      hctr.postcompose (⟨c.equiv, c.equiv.continuous⟩ : C(Q, c.Q))⟩, by
    obtain ⟨L, hL⟩ := hlip
    refine ⟨L, fun x y => ?_⟩
    rw [Geometry.Metric.edistOf_pullbackMetricCross]
    simpa only [DifferentialGeometry.Topology.Homotopy.loopPostcompose_apply, ContinuousMap.coe_mk,
      Diffeomorph.symm_apply_apply] using hL x y⟩

omit boundarylessI compactQ in
private theorem leastArea_eq_leastSpanningArea_standardModelCopy
    (c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E)
    (g : SmoothRiemannianMetric I Q) (γ : ContinuousFreeLoop Q)
    (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    leastArea g γ =
      Geometry.leastSpanningArea (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm)
        (standardModelLoop c g γ hctr hlip) := by
  let Φc : C(Q, c.Q) := ⟨c.equiv, c.equiv.continuous⟩
  have hset : competitorAreas g γ
      = Geometry.spanningDiskAreas (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm)
          (standardModelLoop c g γ hctr hlip) := by
    ext a
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨Φc.comp u.1.map, ?_, ?_⟩
      · rw [mem_spanningDiskCompetitors_iff]
        refine ⟨fun θ => ?_, ?_⟩
        · simp only [ContinuousMap.comp_apply, u.2 θ]
          rfl
        · obtain ⟨L, hL⟩ := u.1.isLipschitz
          refine ⟨L, fun z w => ?_⟩
          rw [Geometry.Metric.edistOf_pullbackMetricCross]
          simpa only [Φc, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
            Diffeomorph.symm_apply_apply] using hL z w
      · beta_reduce
        rw [diskArea_eq_riemannianDiskArea g u.1.map]
        refine (riemannianDiskArea_pullbackMetricCross g c.equiv.symm
          (Φc.comp u.1.map)).trans ?_
        have harg : (fun z : Disk => c.equiv.symm ((Φc.comp u.1.map) z)) = u.1.map := by
          funext z
          simp only [Φc, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
          exact Diffeomorph.symm_apply_apply c.equiv (u.1.map z)
        rw [harg]
    · rintro ⟨u', hu', rfl⟩
      rw [mem_spanningDiskCompetitors_iff] at hu'
      obtain ⟨htr, L, hL⟩ := hu'
      let vmap : C(Disk, Q) :=
        ⟨fun z => c.equiv.symm (u' z), c.equiv.symm.continuous.comp u'.continuous⟩
      have hv : ∃ L : ℝ≥0, ∀ z w : Disk, riemannianEDistOf g (vmap z) (vmap w)
          ≤ (L : ℝ≥0∞) * edist z w := by
        refine ⟨L, fun z w => ?_⟩
        simp only [vmap, ContinuousMap.coe_mk]
        rw [← Geometry.Metric.edistOf_pullbackMetricCross]
        exact hL z w
      refine ⟨⟨⟨vmap, hv⟩, ?_⟩, ?_⟩
      · intro θ
        simp only [vmap, ContinuousMap.coe_mk]
        rw [htr θ]
        exact Diffeomorph.symm_apply_apply c.equiv (γ θ)
      · simp only [vmap, ContinuousMap.coe_mk]
        exact (diskArea_eq_riemannianDiskArea g (fun z => c.equiv.symm (u' z))).trans
          (riemannianDiskArea_pullbackMetricCross g c.equiv.symm u').symm
  rw [leastArea, Geometry.leastSpanningArea, hset]

variable [connectedQ : ConnectedSpace Q]

theorem leastArea_nearby_upper_bound (g : SmoothRiemannianMetric I Q) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (γ₀ γ₁ : ContinuousFreeLoop Q),
        IsContractibleLoop γ₀ → IsContractibleLoop γ₁ →
        IsLipschitzLoop g γ₀ → IsLipschitzLoop g γ₁ →
        loopUniformDistance g γ₀ γ₁ < ρ →
        leastArea g γ₁ ≤ leastArea g γ₀ +
          C * loopUniformDistance g γ₀ γ₁ * (loopLength g γ₀ + loopLength g γ₁) := by
  obtain ⟨ρ, C, hρ, hC, hA⟩ := rfs_nearby_loop_annulus g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro γ₀ γ₁ hctr₀ hctr₁ hlip₀ hlip₁ hnear
  obtain ⟨A, _, _, _, harea, hattach⟩ := hA γ₀ γ₁ hlip₀ hlip₁ hnear
  exact (leastArea_le_add_of_disk_attachment g γ₀ γ₁ hctr₀ hlip₀ A
    hattach).trans (add_le_add le_rfl harea)

theorem leastArea_nearby_abs_bound (g : SmoothRiemannianMetric I Q) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (γ₀ γ₁ : ContinuousFreeLoop Q),
        IsContractibleLoop γ₀ → IsContractibleLoop γ₁ →
        IsLipschitzLoop g γ₀ → IsLipschitzLoop g γ₁ →
        loopUniformDistance g γ₀ γ₁ < ρ →
        |leastArea g γ₀ - leastArea g γ₁| ≤
          C * loopUniformDistance g γ₀ γ₁ * (loopLength g γ₀ + loopLength g γ₁) := by
  obtain ⟨ρ, C, hρ, hC, hbound⟩ := leastArea_nearby_upper_bound g
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro γ₀ γ₁ hctr₀ hctr₁ hlip₀ hlip₁ hnear
  have h₁ := hbound γ₀ γ₁ hctr₀ hctr₁ hlip₀ hlip₁ hnear
  have hnear' : loopUniformDistance g γ₁ γ₀ < ρ := by
    rwa [loopUniformDistance_comm]
  have h₀ := hbound γ₁ γ₀ hctr₁ hctr₀ hlip₁ hlip₀ hnear'
  rw [loopUniformDistance_comm, add_comm (loopLength g γ₁)] at h₀
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem riemannianCurveLength_pullbackMetricCross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (γ : ℝ → A) (a b : ℝ) :
    Geometry.Metric.CurveVariation.riemannianCurveLength (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) γ a b =
      Geometry.Metric.CurveVariation.riemannianCurveLength g (fun t => Ψ (γ t)) a b := by
  unfold Geometry.Metric.CurveVariation.riemannianCurveLength
  refine congrArg sSup (congrArg Set.range (funext fun p => ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]

theorem loopLength_pullbackMetricCross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [I.Boundaryless] [T2Space Q] [CompactSpace Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
    [T2Space A] [CompactSpace A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (γ : ContinuousFreeLoop A)
    (hlip : IsLipschitzLoop (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) γ)
    (hlip' : IsLipschitzLoop g ((⟨Ψ, Ψ.continuous⟩ : C(A, Q)).comp γ)) :
    loopLength (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) γ =
      loopLength g ((⟨Ψ, Ψ.continuous⟩ : C(A, Q)).comp γ) := by
  have h₁ := loopLength_eq_riemannianCurveLength (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) γ hlip
  have h₂ := loopLength_eq_riemannianCurveLength g ((⟨Ψ, Ψ.continuous⟩ : C(A, Q)).comp γ) hlip'
  rw [riemannianCurveLength_pullbackMetricCross g Ψ (loopLift γ) 0 1] at h₁
  exact ENNReal.ofReal_eq_ofReal_iff (loopLength_nonneg _ _) (loopLength_nonneg _ _) |>.mp
    (h₁.trans h₂.symm)

theorem riemannianDiskArea_pullbackDiffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (u : Disk → A) :
    Geometry.riemannianDiskArea (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) u =
      Geometry.riemannianDiskArea g (fun z => Ψ (u z)) := by
  rw [Geometry.riemannianDiskArea, Geometry.riemannianDiskArea]
  refine integral_congr_ae ?_
  filter_upwards [Geometry.ae_disk_interior] with z hz
  rw [Geometry.riemannianAreaDensity_pullbackMetricCross]
  refine Geometry.riemannianAreaDensity_congr g ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  simp only [Geometry.diskExtension, Function.comp_apply]

theorem diskArea_pullbackDiffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (u : Disk → A) :
    diskArea (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) u = diskArea g (fun z => Ψ (u z)) := by
  rw [diskArea_eq_riemannianDiskArea, diskArea_eq_riemannianDiskArea,
    riemannianDiskArea_pullbackDiffeo]

theorem competitorAreas_pullbackDiffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (γ : ContinuousFreeLoop A) :
    competitorAreas (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) γ =
      competitorAreas g ((⟨Ψ, Ψ.continuous⟩ : C(A, Q)).comp γ) := by
  classical
  ext a
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨⟨⟨fun z => Ψ (u.1.map z), Ψ.continuous.comp u.1.map.continuous⟩,
      u.1.isLipschitz.choose, ?_⟩, ?_⟩, ?_⟩
    · intro z w
      have h := u.1.isLipschitz.choose_spec z w
      simp only [ContinuousMap.coe_mk] at h ⊢
      rw [← DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
      exact h
    · intro θ
      have h := u.2 θ
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h ⊢
      rw [h]
    · exact (diskArea_pullbackDiffeo g Ψ u.1.map).symm
  · rintro ⟨v, rfl⟩
    refine ⟨⟨⟨⟨fun z => Ψ.symm (v.1.map z), Ψ.symm.continuous.comp v.1.map.continuous⟩,
      v.1.isLipschitz.choose, ?_⟩, ?_⟩, ?_⟩
    · intro z w
      have h := v.1.isLipschitz.choose_spec z w
      simp only [ContinuousMap.coe_mk] at h ⊢
      rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
      simpa only [Diffeomorph.apply_symm_apply] using h
    · intro θ
      have h := v.2 θ
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h ⊢
      rw [h, Ψ.symm_apply_apply]
    · simp only [ContinuousMap.coe_mk]
      rw [diskArea_pullbackDiffeo]
      exact congrArg (diskArea g) (funext fun z => Ψ.apply_symm_apply (v.1.map z))

theorem short_loop_disk_bridge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [I.Boundaryless] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    (g : SmoothRiemannianMetric I Q) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 ≤ K ∧
      ∀ (γ : ContinuousFreeLoop Q), IsLipschitzLoop g γ → loopLength g γ < σ →
        ∃ u : DiskCompetitor g γ, diskArea g u.1.map ≤ K * loopLength g γ ^ 2 := by
  classical
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q) (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let _ : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  have _ : T3Space c.Q := inferInstance
  let Ψ : c.Q ≃ₘ⟮𝓘(ℝ, E), I⟯ Q := c.equiv.symm
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ
  obtain ⟨σ₀, K₀, hσ₀, hK₀, hfill⟩ := Geometry.exists_short_loop_filling_bound g'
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
  have hlen' : Geometry.riemannianCurveLength g' (loopLift γ') 0 1 = loopLength g γ := by
    rw [← loopLength_eq_riemannianCurveLength_real' g' γ' hlip', hlen]
  have hshort' : Geometry.riemannianCurveLength g' (loopLift γ') 0 1 < (σ₀ : ℝ) := by
    rw [hlen']; exact hshort
  obtain ⟨u, hu, huarea⟩ := hfill γ' hlip.choose hLip' hshort'
  rw [mem_spanningDiskCompetitors_iff] at hu
  obtain ⟨htr, L, hL⟩ := hu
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
      _ = Geometry.riemannianDiskArea g' u := diskArea_eq_riemannianDiskArea g' u
      _ ≤ (K₀ : ℝ) * Geometry.riemannianCurveLength g' (loopLift γ') 0 1 ^ 2 := huarea
      _ = (K₀ : ℝ) * loopLength g γ ^ 2 := by rw [hlen']

def IsWeaklyMonotoneCircleMap (ψ : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧ Monotone φ ∧
    (∀ t, φ (t + 1) = φ t + 1) ∧
      ∀ t : ℝ, ψ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = (φ t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)

theorem isWeaklyMonotoneCircleMap_id :
    IsWeaklyMonotoneCircleMap (ContinuousMap.id DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :=
  ⟨id, continuous_id, monotone_id, fun _ => rfl, fun _ => rfl⟩

abbrev WeakDiskCompetitor (g : SmoothRiemannianMetric I Q) (γ : ContinuousFreeLoop Q) :=
  {u : LipschitzDisk g // ∃ ψ : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, DifferentialGeometry.Topology.Homotopy.LoopModel.Circle),
    IsWeaklyMonotoneCircleMap ψ ∧ ∀ θ, u.map (diskBoundary θ) = γ (ψ θ)}

include finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem rfs_weak_boundary_trace (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (ψ : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
    (hψ : IsWeaklyMonotoneCircleMap ψ)
    (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ)
    (hctr' : IsContractibleLoop (γ.comp ψ)) (hlip' : IsLipschitzLoop g (γ.comp ψ)) :
    leastArea g (γ.comp ψ) = leastArea g γ := by
  classical
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let _ : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  have _ : T3Space c.Q := inferInstance
  obtain ⟨φ, hc, hm, hp, hlift⟩ := hψ
  rw [leastArea_eq_leastSpanningArea_standardModelCopy c g (γ.comp ψ) hctr' hlip',
    leastArea_eq_leastSpanningArea_standardModelCopy c g γ hctr hlip]
  exact Geometry.leastSpanningArea_comp_weak_boundary
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm)
    (standardModelLoop c g γ hctr hlip)
    (standardModelLoop c g (γ.comp ψ) hctr' hlip') ψ hc hm hp hlift rfl

theorem leastArea_eq_weak_boundary_infimum (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    leastArea g γ =
      sInf (Set.range (fun u : WeakDiskCompetitor g γ => diskArea g u.1.map)) := by
  let S := Set.range (fun u : WeakDiskCompetitor g γ => diskArea g u.1.map)
  have hS : S.Nonempty := by
    obtain ⟨u⟩ := rfs_disk_competitor_exists g γ hctr hlip
    exact ⟨diskArea g u.1.map,
      ⟨u.1, ContinuousMap.id _, isWeaklyMonotoneCircleMap_id, u.2⟩, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact diskArea_nonneg _ _
  apply le_antisymm
  · apply le_csInf hS
    rintro _ ⟨u, rfl⟩
    obtain ⟨ψ, hψ, hu⟩ := u.2
    have hctr' : IsContractibleLoop (γ.comp ψ) := by
      obtain ⟨q, hq⟩ := hctr
      exact ⟨q, hq.comp (ContinuousMap.Homotopic.refl ψ)⟩
    have hlip' := u.1.isLipschitz_trace g (γ.comp ψ) hu
    rw [← rfs_weak_boundary_trace g γ ψ hψ hctr hlip hctr' hlip']
    exact leastArea_le_competitor g (γ.comp ψ) ⟨u.1, hu⟩
  · apply le_csInf (competitorAreas_nonempty g γ hctr hlip)
    rintro _ ⟨u, rfl⟩
    exact csInf_le hb ⟨⟨u.1, ContinuousMap.id _, isWeaklyMonotoneCircleMap_id, u.2⟩, rfl⟩

include finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem leastArea_circle_homeomorph (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (ψ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
    (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ)
    (hctr' : IsContractibleLoop (γ.comp ⟨ψ, ψ.continuous⟩))
    (hlip' : IsLipschitzLoop g (γ.comp ⟨ψ, ψ.continuous⟩)) :
    leastArea g (γ.comp ⟨ψ, ψ.continuous⟩) = leastArea g γ := by
  classical
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let _ : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  have _ : T3Space c.Q := inferInstance
  rw [leastArea_eq_leastSpanningArea_standardModelCopy c g (γ.comp ⟨ψ, ψ.continuous⟩)
      hctr' hlip',
    leastArea_eq_leastSpanningArea_standardModelCopy c g γ hctr hlip]
  exact Geometry.leastSpanningArea_comp_homeomorphism
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm)
    (standardModelLoop c g γ hctr hlip)
    (standardModelLoop c g (γ.comp ⟨ψ, ψ.continuous⟩) hctr' hlip') ψ rfl

omit connectedQ in
theorem leastArea_metric_comparison (g h : SmoothRiemannianMetric I Q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hmetric : ∀ q (v : TangentSpace I q),
      a ^ 2 * g.inner q v v ≤ h.inner q v v ∧ h.inner q v v ≤ b ^ 2 * g.inner q v v)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ)
    (hlipg : IsLipschitzLoop g γ) (hliph : IsLipschitzLoop h γ) :
    a ^ 2 * leastArea g γ ≤ leastArea h γ ∧
      leastArea h γ ≤ b ^ 2 * leastArea g γ := by
  classical
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  have _ : T3Space c.Q := inferInstance
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm
  let h' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h c.equiv.symm
  let γg : Geometry.lipschitzContractibleLoop g' :=
    standardModelLoop c g γ hctr hlipg
  let γh : Geometry.lipschitzContractibleLoop h' :=
    standardModelLoop c h γ hctr hliph
  have htraceg : γg.val.val =
      DifferentialGeometry.Topology.Homotopy.LoopModel.loopPostcompose (⟨c.equiv, c.equiv.continuous⟩ : C(Q, c.Q)) γ := rfl
  have htraceh : DifferentialGeometry.Topology.Homotopy.LoopModel.loopPostcompose (⟨c.equiv, c.equiv.continuous⟩ : C(Q, c.Q)) γ =
      γh.val.val := rfl
  have htrace' : γg.val.val = γh.val.val := htraceg.trans htraceh
  have hmetric' : ∀ q (v : TangentSpace 𝓘(ℝ, E) q),
      a ^ 2 * g'.inner q v v ≤ h'.inner q v v ∧
        h'.inner q v v ≤ b ^ 2 * g'.inner q v v := by
    intro q v
    change a ^ 2 * (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm).inner q v v ≤
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h c.equiv.symm).inner q v v ∧
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h c.equiv.symm).inner q v v ≤
        b ^ 2 * (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g c.equiv.symm).inner q v v
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact hmetric (c.equiv.symm q)
      ((mfderiv 𝓘(ℝ, E) I (c.equiv.symm : c.Q → Q) q) v)
  rw [leastArea_eq_leastSpanningArea_standardModelCopy c g γ hctr hlipg,
    leastArea_eq_leastSpanningArea_standardModelCopy c h γ hctr hliph]
  let U : TopologicalSpace.Opens c.Q :=
    DifferentialGeometry.Topology.loopComponentOpen E γg.val.val
  have hUclosed : IsClosed (U : Set c.Q) :=
    DifferentialGeometry.Topology.isClosed_loopComponentOpen E γg.val.val
  let _ : ConnectedSpace U :=
    DifferentialGeometry.Topology.loopComponentOpen_connectedSpace E γg.val.val
  let _ : CompactSpace U :=
    DifferentialGeometry.Topology.loopComponentOpen_compactSpace E γg.val.val
  have _ : T3Space U := inferInstance
  have hsubg : ∀ θ, γg.val.val θ ∈ U := by
    intro θ
    change γg.val.val θ ∈
      (DifferentialGeometry.Topology.loopComponentOpen E γg.val.val : Set c.Q)
    rw [DifferentialGeometry.Topology.loopComponentOpen_coe]
    exact DifferentialGeometry.Topology.loop_mem_component γg.val.val θ
  have hsubh : ∀ θ, γh.val.val θ ∈ U := by
    intro θ
    rw [← congrArg (fun η : DifferentialGeometry.Topology.freeLoop c.Q => η θ) htrace']
    exact hsubg θ
  let γU : Geometry.lipschitzContractibleLoop (g'.restrictOpen U) :=
    Geometry.lipschitzContractibleLoopInOpen g' U hUclosed γg.val.val γg.val.property
      hsubg γg.property.choose_spec
  let γV : Geometry.lipschitzContractibleLoop (h'.restrictOpen U) :=
    Geometry.lipschitzContractibleLoopInOpen h' U hUclosed γh.val.val γh.val.property
      hsubh γh.property.choose_spec
  have htraceU : γU.val = γV.val := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro θ
    exact Subtype.ext (congrArg
      (fun η : DifferentialGeometry.Topology.freeLoop c.Q => η θ) htrace')
  have hmetricU : ∀ q (v : TangentSpace 𝓘(ℝ, E) q),
      a ^ 2 * (g'.restrictOpen U).inner q v v ≤ (h'.restrictOpen U).inner q v v ∧
        (h'.restrictOpen U).inner q v v ≤ b ^ 2 * (g'.restrictOpen U).inner q v v := by
    intro q v
    rw [SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner]
    exact hmetric' q v
  have hgU := Geometry.leastSpanningArea_eq_restrictOpen_of_isClosed g' hUclosed
    γg.val.val γg.val.property hsubg γg.property.choose_spec
  have hhU := Geometry.leastSpanningArea_eq_restrictOpen_of_isClosed h' hUclosed
    γh.val.val γh.val.property hsubh γh.property.choose_spec
  rw [hgU, hhU]
  exact Geometry.leastSpanningArea_metric_bounds (g'.restrictOpen U) (h'.restrictOpen U)
    ha (ha.trans_le hab) (fun q v => (hmetricU q v).1) (fun q v => (hmetricU q v).2)
    γU γV htraceU

omit connectedQ in
theorem regularLeastArea_metric_comparison (g h : SmoothRiemannianMetric I Q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hmetric : ∀ q (v : TangentSpace I q),
      a ^ 2 * g.inner q v v ≤ h.inner q v v ∧ h.inner q v v ≤ b ^ 2 * g.inner q v v)
    (γ : ContractibleRegularLoop (I := I) (Q := Q)) :
    a ^ 2 * regularLeastArea g γ ≤ regularLeastArea h γ ∧
      regularLeastArea h γ ≤ b ^ 2 * regularLeastArea g γ :=
  leastArea_metric_comparison g h ha hab hmetric γ.1.toContinuousLoop γ.2
    (γ.1.isLipschitz g) (γ.1.isLipschitz h)

omit connectedQ in
theorem leastArea_scale (g : SmoothRiemannianMetric I Q) {c : ℝ} (hc : 0 < c)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    leastArea (scaleMetric c hc g) γ =
      c * leastArea g γ := by
  have hmetric : ∀ q (v : TangentSpace I q),
      (Real.sqrt c) ^ 2 * g.inner q v v ≤ (scaleMetric c hc g).inner q v v ∧
      (scaleMetric c hc g).inner q v v ≤ (Real.sqrt c) ^ 2 * g.inner q v v := by
    intro q v
    simp [Real.sq_sqrt hc.le]
  have h := leastArea_metric_comparison g (scaleMetric c hc g)
    (Real.sqrt_pos.mpr hc) (le_refl (Real.sqrt c)) hmetric γ hctr hlip
    ((isLipschitzLoop_metric_iff g (scaleMetric c hc g) γ).mp hlip)
  simpa only [Real.sq_sqrt hc.le] using le_antisymm h.2 h.1

include finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem rfs_short_loop_fillings (g : SmoothRiemannianMetric I Q) :
    ∃ σ K₀ : ℝ, 0 < σ ∧ 0 ≤ K₀ ∧
      (∀ (γ : ContinuousFreeLoop Q), IsLipschitzLoop g γ → loopLength g γ < σ →
        ∃ u : DiskCompetitor g γ, diskArea g u.1.map ≤ K₀ * loopLength g γ ^ 2) ∧
      (∀ (K : Type uK) [TopologicalSpace K] [CompactSpace K]
        (Γ : RegularFamily (I := I) (Q := Q) K),
        (∀ k, loopLength g (Γ k).1.toContinuousLoop < σ) →
        ∃ F : C(Icc (0 : ℝ) 1 × K, ContractibleRegularLoop (I := I) (Q := Q)),
          (∀ k, F (⟨0, by simp⟩, k) = Γ k) ∧
          ∀ k, F (⟨1, by simp⟩, k) = constantContractibleRegularLoop ((Γ k).1 0)) ∧
      ((∀ q : Q, Subsingleton (HomotopyGroup (Fin 2) Q q)) →
        ∀ (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2)),
          (∀ k, loopLength g (Γ k).1.toContinuousLoop < σ) →
          ∃ q : Q, ContinuousMap.Homotopic (contractibleRegularLoopInclusion.comp Γ)
            (ContinuousMap.const (Sphere 2)
              (⟨constantLoops q, DifferentialGeometry.Topology.Homotopy.isContractibleLoop_constant q⟩ :
                ContractibleContinuousLoop Q))) := by
  obtain ⟨σ₁, K₀, hσ₁, hK₀, hfill⟩ := short_loop_disk_bridge g
  obtain ⟨σ₂, hσ₂, hcontract⟩ :=
    Topology.exists_short_regularFamily_contracting_radius (I := I) (Q := Q) g
  obtain ⟨σ₃, hσ₃, hnull⟩ := Topology.exists_short_sphere_family_null_radius_regularFamily (I := I) (Q := Q) g
  refine ⟨min σ₁ (min σ₂ σ₃), K₀, lt_min hσ₁ (lt_min hσ₂ hσ₃), hK₀, ?_, ?_, ?_⟩
  · intro γ hlip hshort
    exact hfill γ hlip (lt_of_lt_of_le hshort (min_le_left _ _))
  · intro K _ _ Γ hshort
    exact hcontract Γ fun k =>
      lt_of_lt_of_le (hshort k) (le_trans (min_le_right _ _) (min_le_left _ _))
  · intro hpi Γ hshort
    exact hnull hpi Γ fun k =>
      lt_of_lt_of_le (hshort k) (le_trans (min_le_right _ _) (min_le_right _ _))

theorem short_loop_disk (g : SmoothRiemannianMetric I Q) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ (γ : ContinuousFreeLoop Q), IsLipschitzLoop g γ → loopLength g γ < σ →
        ∃ u : DiskCompetitor g γ, diskArea g u.1.map ≤ K * loopLength g γ ^ 2 := by
  obtain ⟨σ, K, hσ, hK, hfill⟩ := short_loop_disk_bridge g
  exact ⟨σ, hσ, K, hK, hfill⟩

end DifferentialGeometry.Geometry.Measure.Area

namespace DifferentialGeometry.Geometry.Measure.Area

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [ChartedSpace H P] [ChartedSpace G Q] [IsManifold I ∞ P] [IsManifold J ∞ Q]

def _root_.DifferentialGeometry.Geometry.Measure.LipschitzDisk.postcompose (g : SmoothRiemannianMetric I P)
    (h : SmoothRiemannianMetric J Q) (f : C(P, Q)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (u : LipschitzDisk g) : LipschitzDisk h where
  map := f.comp u.map
  isLipschitz := by
    obtain ⟨V, hV⟩ := u.isLipschitz
    refine ⟨L * V, fun z w => ?_⟩
    exact (hf (u.map z) (u.map w)).trans (by
      simpa only [ENNReal.coe_mul, mul_assoc] using
        mul_le_mul' (le_refl (L : ℝ≥0∞)) (hV z w))

def _root_.DifferentialGeometry.Geometry.Measure.DiskCompetitor.postcompose (g : SmoothRiemannianMetric I P)
    (h : SmoothRiemannianMetric J Q) (f : C(P, Q)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (γ : ContinuousFreeLoop P) (u : DiskCompetitor g γ) :
    DiskCompetitor h (f.comp γ) := by
  refine ⟨u.1.postcompose g h f L hf, fun θ => ?_⟩
  exact congrArg f (u.2 θ)

variable [finiteDimensionalE : FiniteDimensional ℝ E]
  [finiteDimensionalF : FiniteDimensional ℝ F]
  [boundarylessI : I.Boundaryless] [boundarylessJ : J.Boundaryless]
  [t2P : T2Space P] [t2Q : T2Space Q]
  [compactP : CompactSpace P] [compactQ : CompactSpace Q]

theorem leastArea_postcompose_le (g : SmoothRiemannianMetric I P)
    (h : SmoothRiemannianMetric J Q) (f : C(P, Q)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (γ : ContinuousFreeLoop P) (hctr : IsContractibleLoop γ)
    (hlip : IsLipschitzLoop g γ) :
    DifferentialGeometry.Geometry.Measure.Area.leastArea h (f.comp γ) ≤
        (L : ℝ) ^ 2 * DifferentialGeometry.Geometry.Measure.Area.leastArea g γ := by
  have hcomp (u : DiskCompetitor g γ) :
      DifferentialGeometry.Geometry.Measure.Area.leastArea h (f.comp γ) ≤
          (L : ℝ) ^ 2 * diskArea g u.1.map := by
    exact (DifferentialGeometry.Geometry.Measure.Area.leastArea_le_competitor h (f.comp γ)
      (DifferentialGeometry.Geometry.Measure.DiskCompetitor.postcompose g h f L hf γ u)).trans
        (diskArea_lipschitz_comp g h f L hf u.1)
  by_cases hzero : (L : ℝ) = 0
  · obtain ⟨u⟩ := rfs_disk_competitor_exists g γ hctr hlip
    simpa only [hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] using hcomp u
  · have hpos : 0 < (L : ℝ) ^ 2 := sq_pos_of_ne_zero hzero
    have hdiv : DifferentialGeometry.Geometry.Measure.Area.leastArea h (f.comp γ) / (L : ℝ) ^ 2 ≤
          DifferentialGeometry.Geometry.Measure.Area.leastArea g γ := by
      apply le_csInf (DifferentialGeometry.Geometry.Measure.Area.competitorAreas_nonempty g γ hctr hlip)
      rintro _ ⟨u, rfl⟩
      apply (div_le_iff₀ hpos).mpr
      simpa only [mul_comm] using hcomp u
    simpa only [mul_comm] using (div_le_iff₀ hpos).mp hdiv

end DifferentialGeometry.Geometry.Measure.Area

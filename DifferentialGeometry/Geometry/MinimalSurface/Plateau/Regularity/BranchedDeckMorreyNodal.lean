/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Analysis.Calculus.SecondDerivative.VanishingHessian
public import DifferentialGeometry.Analysis.Calculus.Inverse.PuncturedHessian
public import DifferentialGeometry.Analysis.Complex.NormalizedGradient
public import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientGraphHessian
public import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientLeadingPlane
public import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientNormalHessian
public import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientNormalizedGraph
public import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientRootLowerMeasurable
public import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientZero
public import DifferentialGeometry.Geometry.HarmonicMap.ConformalRank
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BranchedCoordinate
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BranchedDeckWeakEquation
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BranchedDeckWeakGauge
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.RootCoordinateSecondDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section

section
open Set Metric Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open scoped Topology ContDiff Manifold

theorem DiskRegularity.morrey_normalized_height_hessian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {m : ℕ} (hm : 1 ≤ m) {B : ℂ → (Fin (Module.finrank ℝ E) → ℂ)}
    (hB : ContDiffAt ℝ 1 B a) (hBne : B a ≠ 0)
    (hfactor : ∀ᶠ z in 𝓝 a,
      (fun i => chartComplexGradient (diskExtension u a) (diskExtension u) i z) =
        (z - a) ^ m • B z)
    {N : E}
    (hN : chartLeadingPlaneProjection g (diskExtension u a) (diskExtension u a)
      (B a) N = 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hae : a ∈ e.source) (hea : e a = 0)
    (hei1 : ContDiffOn ℝ 1 (e.symm : ℂ → ℂ) e.target)
    (hei2 : ContDiffOn ℝ 2 (e.symm : ℂ → ℂ) (e.target \ {(0 : ℂ)}))
    (heiBound : ∃ K > 0, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      ‖fderiv ℝ (fderiv ℝ (e.symm : ℂ → ℂ)) w‖ ≤ K)
    (hepower :
      let p := diskExtension u a
      let proj := chartLeadingPlaneProjection g p p (B a)
      let F : ℂ → ℂ := fun z => proj (extChartAt 𝓘(ℝ, E) p (diskExtension u z))
      ∀ z ∈ e.source, F z = F a + (e z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) :
    let p := diskExtension u a
    let Q := chartGramBilin g p p
    let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
    let F : ℂ → ℂ := fun z => chartLeadingPlaneProjection g p p (B a) (X z)
    let H : ℂ → ℝ := fun w => Q N (X (e.symm w) - X a)
    (∀ w ∈ e.target, F (e.symm w) = F a + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
      ContDiffAt ℝ 2 H 0 ∧ fderiv ℝ H 0 = 0 ∧
      fderiv ℝ (fderiv ℝ H) 0 = 0 ∧
      ∃ C > 0, ∀ᶠ w in 𝓝 (0 : ℂ),
        ‖fderiv ℝ (fderiv ℝ H) w‖ ≤ C * ‖w‖ ^ m := by
  let p := diskExtension u a
  let Q := chartGramBilin g p p
  let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
  let h : ℂ → ℝ := fun z => Q N (X z)
  have hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension u)
      (ball (0 : ℂ) 1) := hu.smoothInterior.of_le (by norm_num)
  have hUa := hU.contMDiffAt (isOpen_ball.mem_nhds ha)
  have hsrc : diskExtension u a ∈ (chartAt E p).source := mem_chart_source E p
  have hnull := chartComplexGradient_leading_isotropic g isOpen_ball hU hu.conformal
    ha hsrc hB.continuousAt hfactor
  have hzero := chartLeadingPlaneProjection_normal_coefficient_eq_zero g
    hsrc hBne hnull hN
  obtain ⟨C, hC, hHess⟩ := chartComplexGradient_normal_hessian_bound
    hUa hsrc hB hfactor (Q N) hzero
  have hU2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 (diskExtension u) a :=
    (hu.smoothInterior.contMDiffAt (isOpen_ball.mem_nhds ha)).of_le (by norm_num)
  have hX : ContDiffAt ℝ 2 X a :=
    ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := 2) hsrc).comp a hU2).contDiffAt
  have hh : ContDiffAt ℝ 2 h a := (Q N).contDiff.contDiffAt.comp a hX
  have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hm)
  have hgradzero (i : Fin (Module.finrank ℝ E)) :
      chartComplexGradient p (diskExtension u) i a = 0 := by
    have hi := congrFun hfactor.self_of_nhds i
    simpa only [sub_self, zero_pow hm0, zero_smul, Pi.zero_apply] using hi
  have hDu := (chartComplexGradient_eq_zero_iff_mfderiv_eq_zero hUa hsrc).mp hgradzero
  have hDX : fderiv ℝ X a = 0 := by
    ext v
    have hc := mfderiv_comp_apply a
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := 1) hsrc).mdifferentiableAt
        (by norm_num)) (hUa.mdifferentiableAt (by norm_num)) v
    rw [mfderiv_eq_fderiv] at hc
    change fderiv ℝ X a v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (diskExtension u a)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a v) at hc
    rw [hDu] at hc
    change fderiv ℝ X a v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (diskExtension u a)
        (0 : E) at hc
    exact hc.trans (map_zero _)
  have hDh : fderiv ℝ h a = 0 := by
    have hd : HasFDerivAt h ((Q N).comp (fderiv ℝ X a)) a :=
      (Q N).hasFDerivAt.comp a (hX.differentiableAt (by norm_num)).hasFDerivAt
    rw [hd.fderiv, hDX, ContinuousLinearMap.comp_zero]
  have h0t : (0 : ℂ) ∈ e.target := by simpa only [hea] using e.map_source hae
  have hi0 : e.symm 0 = a := by rw [← hea]; exact e.left_inv hae
  have hσ : ContDiffAt ℝ 1 (e.symm : ℂ → ℂ) 0 :=
    hei1.contDiffAt (e.open_target.mem_nhds h0t)
  have hσ2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 2 (e.symm : ℂ → ℂ) w := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds h0t),
      self_mem_nhdsWithin] with w hw hw0
    exact hei2.contDiffAt ((e.open_target.sdiff isClosed_singleton).mem_nhds ⟨hw, hw0⟩)
  have htransport := DifferentialGeometry.Analysis.contDiffAt_comp_of_vanishing_hessian
    hm hh hDh ⟨C, hC, hHess.mono fun _ hz => hz.2⟩ hσ hi0 hσ2 heiBound
  refine ⟨?_, ?_⟩
  · intro w hw
    have hp := hepower (e.symm w) (e.map_target hw)
    rw [e.right_inv hw] at hp
    exact hp
  · simpa only [h, map_sub] using htransport
end

section
open Set Metric Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open scoped Topology ContDiff Manifold

theorem DiskRegularity.morrey_normalized_height_hessian_bound_of_root_coordinate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {m : ℕ} (hm : 1 ≤ m) {B : ℂ → (Fin (Module.finrank ℝ E) → ℂ)}
    (hB : ContDiffAt ℝ 1 B a) (hBne : B a ≠ 0)
    (hfactor : ∀ᶠ z in 𝓝 a,
      (fun i => chartComplexGradient (diskExtension u a) (diskExtension u) i z) =
        (z - a) ^ m • B z)
    {N : E}
    (hN : chartLeadingPlaneProjection g (diskExtension u a) (diskExtension u a)
      (B a) N = 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hae : a ∈ e.source) (hea : e a = 0)
    (hei1 : ContDiffOn ℝ 1 (e.symm : ℂ → ℂ) e.target)
    (he2 : ContDiffOn ℝ 2 (e : ℂ → ℂ) (e.source \ {a}))
    (hei2 : ContDiffOn ℝ 2 (e.symm : ℂ → ℂ) (e.target \ {(0 : ℂ)}))
    (heliteral :
      let p := diskExtension u a
      let proj := chartLeadingPlaneProjection g p p (B a)
      let F : ℂ → ℂ := fun z => proj (extChartAt 𝓘(ℝ, E) p (diskExtension u z))
      (e : ℂ → ℂ) = (fun z : ℂ => if z = a then 0 else
        (z - a) * Complex.exp
          (Complex.log (((m + 1 : ℕ) : ℂ) * (F z - F a) / (z - a) ^ (m + 1)) /
            ((m + 1 : ℕ) : ℂ))))
    (hepower :
      let p := diskExtension u a
      let proj := chartLeadingPlaneProjection g p p (B a)
      let F : ℂ → ℂ := fun z => proj (extChartAt 𝓘(ℝ, E) p (diskExtension u z))
      ∀ z ∈ e.source, F z = F a + (e z) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) :
    let p := diskExtension u a
    let Q := chartGramBilin g p p
    let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
    let F : ℂ → ℂ := fun z => chartLeadingPlaneProjection g p p (B a) (X z)
    let H : ℂ → ℝ := fun w => Q N (X (e.symm w) - X a)
    (∀ w ∈ e.target, F (e.symm w) = F a + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
      ContDiffAt ℝ 2 H 0 ∧ fderiv ℝ H 0 = 0 ∧
      fderiv ℝ (fderiv ℝ H) 0 = 0 ∧
      ∃ C > 0, ∀ᶠ w in 𝓝 (0 : ℂ),
        ‖fderiv ℝ (fderiv ℝ H) w‖ ≤ C * ‖w‖ ^ m := by
  obtain ⟨r, C, hr, hC, _, hbound⟩ :=
    _root_.DiskRegularity.morrey_root_coordinate_second_derivative_bound
      hu ha hB hBne hfactor e hae heliteral
  have hforward : ∃ C > 0, ∀ᶠ z in 𝓝[≠] a,
      ‖fderiv ℝ (fderiv ℝ (e : ℂ → ℂ)) z‖ ≤ C := by
    refine ⟨C, hC, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)),
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] a, z ≠ a)] with z hz hza
    exact (hbound z hz hza).2
  have hinverse := DifferentialGeometry.Analysis.exists_eventually_norm_second_fderiv_symm_le
    e hae hea hei1 he2 hei2 hforward
  exact _root_.DiskRegularity.morrey_normalized_height_hessian_bound
    hu ha hm hB hBne hfactor hN e hae hea hei1 hei2 hinverse hepower
end

section
open Set Metric Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open scoped Topology ContDiff Manifold

theorem DiskRegularity.morrey_branched_coordinate_with_normalized_height_hessian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    ∃ (m : ℕ) (B : ℂ → (Fin (Module.finrank ℝ E) → ℂ)),
      ContDiffAt ℝ 1 B a ∧ B a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a,
        (fun k => chartComplexGradient (E := E)
          (diskExtension u a) (diskExtension u) k z) = (z - a) ^ m • B z) ∧
      (¬ Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a) → 1 ≤ m) ∧
      let p := diskExtension u a
      let proj := chartLeadingPlaneProjection g p p (B a)
      let F : ℂ → ℂ := fun z => proj (extChartAt 𝓘(ℝ, E) p (diskExtension u z))
      ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
        Metric.closedBall a r ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ z ∈ Metric.closedBall a r, diskExtension u z ∈ (chartAt E p).source) ∧
        (∀ z ∈ Metric.closedBall a r, z ≠ a → (fderiv ℝ F z).IsInvertible) ∧
        (∀ z ∈ Metric.closedBall a r, F z = F a ↔ z = a) ∧
        (∀ z ∈ Metric.sphere a r, δ < ‖F z - F a‖) ∧
        let f : Metric.closedBall a r → ℂ := fun z => F z.val
        let S : Set ℂ := Metric.ball (F a) δ \ {F a}
        IsCoveringMap (S.restrictPreimage f) ∧
          (∀ y ∈ S, (f ⁻¹' {y}).encard = ((m + 1 : ℕ) : ℕ∞)) ∧
          let Ψ : ℂ → ℂ := fun z =>
            if z = a then 0 else
              (z - a) * Complex.exp
                (Complex.log
                  (((m + 1 : ℕ) : ℂ) * (F z - F a) / (z - a) ^ (m + 1)) /
                    ((m + 1 : ℕ) : ℂ))
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
            ∃ e : OpenPartialHomeomorph ℂ ℂ,
              e.source = Metric.ball a ρ ∧
              (e : ℂ → ℂ) = Ψ ∧ e a = 0 ∧
              HasFDerivAt Ψ (ContinuousLinearMap.id ℝ ℂ) a ∧
              ContDiffOn ℝ 1 (e : ℂ → ℂ) e.source ∧
              ContDiffOn ℝ 1 (e.symm : ℂ → ℂ) e.target ∧
              ContDiffOn ℝ ∞ (e : ℂ → ℂ) (e.source \ {a}) ∧
              ContDiffOn ℝ ∞ (e.symm : ℂ → ℂ) (e.target \ {0}) ∧
              (∀ z ∈ e.source,
                F z = F a + Ψ z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
              (1 ≤ m → ∀ N : E, proj N = 0 →
                let Q := chartGramBilin g p p
                let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
                let H : ℂ → ℝ := fun w => Q N (X (e.symm w) - X a)
                (∀ w ∈ e.target,
                  F (e.symm w) = F a + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
                  ContDiffAt ℝ 2 H 0 ∧ fderiv ℝ H 0 = 0 ∧
                  fderiv ℝ (fderiv ℝ H) 0 = 0 ∧
                  ∃ C > 0, ∀ᶠ w in 𝓝 (0 : ℂ),
                    ‖fderiv ℝ (fderiv ℝ H) w‖ ≤ C * ‖w‖ ^ m) := by
  obtain ⟨m, B, hB, hBne, hfactor, hrest⟩ :=
    _root_.DiskRegularity.morrey_leading_projection_branched_coordinate hu hγ ha
  have hpositive : ¬ Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a) → 1 ≤ m := by
    intro hbranch
    have hD : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a = 0 := by
      by_contra hnonzero
      exact hbranch ((hu.conformal a ha).injective_mfderiv_iff.mpr hnonzero)
    have hgrad : (fun k => chartComplexGradient (E := E)
        (diskExtension u a) (diskExtension u) k a) = 0 :=
      funext ((hu.chartComplexGradient_eq_zero_iff_mfderiv_eq_zero
        ha (mem_chart_source E (diskExtension u a))).mpr hD)
    have hm : m ≠ 0 := by
      intro hm
      have hcenter := hfactor.self_of_nhds
      apply hBne
      simpa only [hm, pow_zero, one_smul, hgrad] using hcenter.symm
    exact Nat.one_le_iff_ne_zero.mpr hm
  dsimp only at hrest
  obtain ⟨r, δ, hr, hδ, hsub, hchart, hreg, hcenter, hgap, hcover, hcard,
    ρ, hρ, hρr, e, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, hepower⟩ := hrest
  refine ⟨m, B, hB, hBne, hfactor, hpositive, ?_⟩
  dsimp only
  refine ⟨r, δ, hr, hδ, hsub, hchart, hreg, hcenter, hgap, hcover, hcard,
    ρ, hρ, hρr, e, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, hepower, ?_⟩
  intro hm N hN
  have hae : a ∈ e.source := by
    rw [hesource]
    exact mem_ball_self hρ
  refine _root_.DiskRegularity.morrey_normalized_height_hessian_bound_of_root_coordinate
    hu ha hm hB hBne hfactor hN e hae hea heiC1
    (heSmooth.of_le (by norm_num)) (heiSmooth.of_le (by norm_num)) he ?_
  dsimp only
  intro z hz
  have hpoint := hepower z hz
  rw [← congrFun he z] at hpoint
  exact hpoint
end

section
open Set Metric Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open scoped Topology ContDiff Manifold

theorem DiskRegularity.morrey_branched_coordinate_with_normalized_gradient_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    ∃ (m : ℕ) (B : ℂ → (Fin (Module.finrank ℝ E) → ℂ)),
      ContDiffAt ℝ 1 B a ∧ B a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a,
        (fun k => chartComplexGradient (E := E)
          (diskExtension u a) (diskExtension u) k z) = (z - a) ^ m • B z) ∧
      (¬ Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a) → 1 ≤ m) ∧
      let p := diskExtension u a
      let proj := chartLeadingPlaneProjection g p p (B a)
      let F : ℂ → ℂ := fun z => proj (extChartAt 𝓘(ℝ, E) p (diskExtension u z))
      ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
        Metric.closedBall a r ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ z ∈ Metric.closedBall a r, diskExtension u z ∈ (chartAt E p).source) ∧
        (∀ z ∈ Metric.closedBall a r, z ≠ a → (fderiv ℝ F z).IsInvertible) ∧
        (∀ z ∈ Metric.closedBall a r, F z = F a ↔ z = a) ∧
        (∀ z ∈ Metric.sphere a r, δ < ‖F z - F a‖) ∧
        let f : Metric.closedBall a r → ℂ := fun z => F z.val
        let S : Set ℂ := Metric.ball (F a) δ \ {F a}
        IsCoveringMap (S.restrictPreimage f) ∧
          (∀ y ∈ S, (f ⁻¹' {y}).encard = ((m + 1 : ℕ) : ℕ∞)) ∧
          let Ψ : ℂ → ℂ := fun z =>
            if z = a then 0 else
              (z - a) * Complex.exp
                (Complex.log
                  (((m + 1 : ℕ) : ℂ) * (F z - F a) / (z - a) ^ (m + 1)) /
                    ((m + 1 : ℕ) : ℂ))
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
            ∃ e : OpenPartialHomeomorph ℂ ℂ,
              e.source = Metric.ball a ρ ∧
              (e : ℂ → ℂ) = Ψ ∧ e a = 0 ∧
              HasFDerivAt Ψ (ContinuousLinearMap.id ℝ ℂ) a ∧
              ContDiffOn ℝ 1 (e : ℂ → ℂ) e.source ∧
              ContDiffOn ℝ 1 (e.symm : ℂ → ℂ) e.target ∧
              ContDiffOn ℝ ∞ (e : ℂ → ℂ) (e.source \ {a}) ∧
              ContDiffOn ℝ ∞ (e.symm : ℂ → ℂ) (e.target \ {0}) ∧
              (∀ z ∈ e.source,
                F z = F a + Ψ z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
              (1 ≤ m → ∀ N : E, proj N = 0 →
                let Q := chartGramBilin g p p
                let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
                let H : ℂ → ℝ := fun w => Q N (X (e.symm w) - X a)
                (∀ w ∈ e.target,
                  F (e.symm w) = F a + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
                  ContDiffAt ℝ 2 H 0 ∧ fderiv ℝ H 0 = 0 ∧
                  fderiv ℝ (fderiv ℝ H) 0 = 0 ∧
                  (∃ C > 0, ∀ᶠ w in 𝓝 (0 : ℂ),
                    ‖fderiv ℝ (fderiv ℝ H) w‖ ≤ C * ‖w‖ ^ m) ∧
                  let R := Analysis.complexPowerNormalizedGradient m H
                  R 0 = 0 ∧ ∃ ε > 0, ∃ K > 0,
                    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖R w‖ ≤ K * ‖w‖) ∧
                    (∀ w ∈ Metric.ball (0 : ℂ) ε, w ≠ 0 →
                      DifferentiableAt ℝ R w ∧ ‖fderiv ℝ R w‖ ≤ K) ∧
                    LipschitzOnWith (3 * K).toNNReal R (Metric.ball (0 : ℂ) ε)) := by
  obtain ⟨m, B, hB, hBne, hfactor, hpositive, hrest⟩ :=
    _root_.DiskRegularity.morrey_branched_coordinate_with_normalized_height_hessian_bound
      hu hγ ha
  dsimp only at hrest
  obtain ⟨r, δ, hr, hδ, hsub, hchart, hreg, hcenter, hgap, hcover, hcard,
    ρ, hρ, hρr, e, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, hepower, hheight⟩ := hrest
  refine ⟨m, B, hB, hBne, hfactor, hpositive, ?_⟩
  dsimp only
  refine ⟨r, δ, hr, hδ, hsub, hchart, hreg, hcenter, hgap, hcover, hcard,
    ρ, hρ, hρr, e, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, hepower, ?_⟩
  intro hm N hN
  have hnormal := hheight hm N hN
  obtain ⟨hprojection, hC2, hD0, hDD0, hbound⟩ := hnormal
  exact ⟨hprojection, hC2, hD0, hDD0, hbound,
    Analysis.exists_normalized_gradient_bounds_of_hessian_order hm hC2 hD0 hbound⟩
end

section
open Set Metric Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open scoped Topology ContDiff Manifold

theorem DiskRegularity.morrey_branched_coordinate_with_projection_graph_gradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hd3 : Module.finrank ℝ E = 3)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    ∃ (m : ℕ) (B : ℂ → (Fin (Module.finrank ℝ E) → ℂ)),
      ContDiffAt ℝ 1 B a ∧ B a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a,
        (fun k => chartComplexGradient (E := E)
          (diskExtension u a) (diskExtension u) k z) = (z - a) ^ m • B z) ∧
      (¬ Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a) → 1 ≤ m) ∧
      let p := diskExtension u a
      let proj := chartLeadingPlaneProjection g p p (B a)
      let F : ℂ → ℂ := fun z => proj (extChartAt 𝓘(ℝ, E) p (diskExtension u z))
      ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
        Metric.closedBall a r ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ z ∈ Metric.closedBall a r, diskExtension u z ∈ (chartAt E p).source) ∧
        (∀ z ∈ Metric.closedBall a r, z ≠ a → (fderiv ℝ F z).IsInvertible) ∧
        (∀ z ∈ Metric.closedBall a r, F z = F a ↔ z = a) ∧
        (∀ z ∈ Metric.sphere a r, δ < ‖F z - F a‖) ∧
        let f : Metric.closedBall a r → ℂ := fun z => F z.val
        let S : Set ℂ := Metric.ball (F a) δ \ {F a}
        IsCoveringMap (S.restrictPreimage f) ∧
          (∀ y ∈ S, (f ⁻¹' {y}).encard = ((m + 1 : ℕ) : ℕ∞)) ∧
          let Ψ : ℂ → ℂ := fun z =>
            if z = a then 0 else
              (z - a) * Complex.exp
                (Complex.log
                  (((m + 1 : ℕ) : ℂ) * (F z - F a) / (z - a) ^ (m + 1)) /
                    ((m + 1 : ℕ) : ℂ))
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
            ∃ e : OpenPartialHomeomorph ℂ ℂ,
              e.source = Metric.ball a ρ ∧
              (e : ℂ → ℂ) = Ψ ∧ e a = 0 ∧
              HasFDerivAt Ψ (ContinuousLinearMap.id ℝ ℂ) a ∧
              ContDiffOn ℝ 1 (e : ℂ → ℂ) e.source ∧
              ContDiffOn ℝ 1 (e.symm : ℂ → ℂ) e.target ∧
              ContDiffOn ℝ ∞ (e : ℂ → ℂ) (e.source \ {a}) ∧
              ContDiffOn ℝ ∞ (e.symm : ℂ → ℂ) (e.target \ {0}) ∧
              (∀ z ∈ e.source,
                F z = F a + Ψ z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
              (1 ≤ m → ∀ N : E, proj N = 0 →
                let Q := chartGramBilin g p p
                let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
                let H : ℂ → ℝ := fun w => Q N (X (e.symm w) - X a)
                (∀ w ∈ e.target,
                  F (e.symm w) = F a + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
                  ContDiffAt ℝ 2 H 0 ∧ fderiv ℝ H 0 = 0 ∧
                  fderiv ℝ (fderiv ℝ H) 0 = 0 ∧
                  (∃ C > 0, ∀ᶠ w in 𝓝 (0 : ℂ),
                    ‖fderiv ℝ (fderiv ℝ H) w‖ ≤ C * ‖w‖ ^ m) ∧
                  let R := Analysis.complexPowerNormalizedGradient m H
                  R 0 = 0 ∧ ∃ ε > 0, ∃ K > 0,
                    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖R w‖ ≤ K * ‖w‖) ∧
                    (∀ w ∈ Metric.ball (0 : ℂ) ε, w ≠ 0 →
                      DifferentiableAt ℝ R w ∧ ‖fderiv ℝ R w‖ ≤ K) ∧
                    LipschitzOnWith (3 * K).toNNReal R (Metric.ball (0 : ℂ) ε)) ∧
              let Q := chartGramBilin g p p
              let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
              let lift : ℂ → E := fun v => (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
                (fun i => (2 : ℝ) * (v * B a i).re)
              ∃ N : E,
                Q N N = 1 ∧ proj N = 0 ∧
                (∀ v : E, v = lift (proj v) + (Q N v) • N) ∧
                ∀ w ∈ e.target, w ≠ 0 →
                  ∃ eGraph : OpenPartialHomeomorph ℂ ℂ,
                    e.symm w ∈ eGraph.source ∧ eGraph.source ⊆ Metric.ball a r \ {a} ∧
                    (eGraph : ℂ → ℂ) = F ∧
                    ContDiffOn ℝ ∞ (eGraph.symm : ℂ → ℂ) eGraph.target ∧
                    let h : ℂ → ℝ := fun y => Q N (X (eGraph.symm y) - X a)
                    let Hroot : ℂ → ℝ := fun v => Q N (X (e.symm v) - X a)
                    ContDiffOn ℝ ∞ h eGraph.target ∧
                    (∀ y ∈ eGraph.target,
                      X (eGraph.symm y) = X a + lift (y - F a) + h y • N) ∧
                    fderiv ℝ h (F (e.symm w)) =
                      Analysis.complexPowerNormalizedGradient m Hroot w := by
  obtain ⟨m, B, hB, hBne, hfactor, hpositive, hrest⟩ :=
    _root_.DiskRegularity.morrey_branched_coordinate_with_normalized_gradient_bounds
      hu hγ ha
  obtain ⟨r, δ, hr, hδ, hsub, hchart, hreg, hcenter, hgap, hcover, hcard,
    ρ, hρ, hρr, e, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, hepower, hheight⟩ := hrest
  refine ⟨m, B, hB, hBne, hfactor, hpositive, ?_⟩
  refine ⟨r, δ, hr, hδ, hsub, hchart, hreg, hcenter, hgap, hcover, hcard,
    ρ, hρ, hρr, e, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, hepower, hheight, ?_⟩
  let p := diskExtension u a
  let proj := chartLeadingPlaneProjection g p p (B a)
  let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
  let F : ℂ → ℂ := fun z => proj (X z)
  have hUgraph : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u)
      (Metric.ball a r) := hu.smoothInterior.mono (Metric.ball_subset_closedBall.trans hsub)
  have hnull := chartComplexGradient_leading_isotropic (E := E) (M := M) g
    (U := diskExtension u) (s := Metric.ball (0 : ℂ) 1) Metric.isOpen_ball
    (hu.smoothInterior.of_le (WithTop.coe_le_coe.mpr le_top)) hu.conformal
    (a := a) ha (p := p) (mem_chart_source E p) (m := m) (B := B)
    hB.continuousAt hfactor
  obtain ⟨N, hNN, hN, hsplit, hgerms⟩ :=
    chartLeadingPlaneProjection_exists_graph_germs (E := E) (M := M) g hd3
      (U := diskExtension u) (s := Metric.ball a r) Metric.isOpen_ball hUgraph
      (a := a) (Metric.mem_ball_self hr) (p := p)
      (fun z hz => hchart z (Metric.ball_subset_closedBall hz)) (b := B a) hBne hnull
      (fun z hz hza => hreg z (Metric.ball_subset_closedBall hz) hza)
  refine ⟨N, hNN, hN, hsplit, ?_⟩
  intro w hw hw0
  have hzρ : e.symm w ∈ Metric.ball a ρ := hesource ▸ e.map_target hw
  have hzr : e.symm w ∈ Metric.ball a r := _root_.Metric.ball_subset_ball hρr.le hzρ
  have hza : e.symm w ≠ a := by
    intro hza
    have hright := e.right_inv hw
    rw [hza, hea] at hright
    exact hw0 hright.symm
  obtain ⟨eGraph, hwGraph, hGraphSource, heGraph, heiGraph, hh, hgraph⟩ :=
    hgerms (e.symm w) hzr hza
  refine ⟨eGraph, hwGraph, hGraphSource, heGraph, heiGraph, hh, hgraph, ?_⟩
  have hpower (v : ℂ) (hv : v ∈ e.target) :
      F (e.symm v) = F a + v ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
    have hp := hepower (e.symm v) (e.map_target hv)
    rw [← he, e.right_inv hv] at hp
    exact hp
  exact chartLeadingPlaneProjection_graph_fderiv_eq_normalized_gradient
    g p (diskExtension u) a (B a) N m e eGraph heGraph hpower hh w hw hw0 hwGraph
end

section
open Set Metric Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open scoped Topology ContDiff Manifold

theorem DiskRegularity.morrey_branched_coordinate_with_projection_graph_hessian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hd3 : Module.finrank ℝ E = 3)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    ∃ (m : ℕ) (B : ℂ → (Fin (Module.finrank ℝ E) → ℂ)),
      ContDiffAt ℝ 1 B a ∧ B a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a,
        (fun k => chartComplexGradient (E := E)
          (diskExtension u a) (diskExtension u) k z) = (z - a) ^ m • B z) ∧
      (¬ Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a) → 1 ≤ m) ∧
      let p := diskExtension u a
      let proj := chartLeadingPlaneProjection g p p (B a)
      let F : ℂ → ℂ := fun z => proj (extChartAt 𝓘(ℝ, E) p (diskExtension u z))
      ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
        Metric.closedBall a r ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ z ∈ Metric.closedBall a r, diskExtension u z ∈ (chartAt E p).source) ∧
        (∀ z ∈ Metric.closedBall a r, z ≠ a → (fderiv ℝ F z).IsInvertible) ∧
        (∀ z ∈ Metric.closedBall a r, F z = F a ↔ z = a) ∧
        (∀ z ∈ Metric.sphere a r, δ < ‖F z - F a‖) ∧
        let f : Metric.closedBall a r → ℂ := fun z => F z.val
        let S : Set ℂ := Metric.ball (F a) δ \ {F a}
        IsCoveringMap (S.restrictPreimage f) ∧
          (∀ y ∈ S, (f ⁻¹' {y}).encard = ((m + 1 : ℕ) : ℕ∞)) ∧
          let Ψ : ℂ → ℂ := fun z =>
            if z = a then 0 else
              (z - a) * Complex.exp
                (Complex.log
                  (((m + 1 : ℕ) : ℂ) * (F z - F a) / (z - a) ^ (m + 1)) /
                    ((m + 1 : ℕ) : ℂ))
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
            ∃ e : OpenPartialHomeomorph ℂ ℂ,
              e.source = Metric.ball a ρ ∧
              (e : ℂ → ℂ) = Ψ ∧ e a = 0 ∧
              HasFDerivAt Ψ (ContinuousLinearMap.id ℝ ℂ) a ∧
              ContDiffOn ℝ 1 (e : ℂ → ℂ) e.source ∧
              ContDiffOn ℝ 1 (e.symm : ℂ → ℂ) e.target ∧
              ContDiffOn ℝ ∞ (e : ℂ → ℂ) (e.source \ {a}) ∧
              ContDiffOn ℝ ∞ (e.symm : ℂ → ℂ) (e.target \ {0}) ∧
              (∀ z ∈ e.source,
                F z = F a + Ψ z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
              (1 ≤ m → ∀ N : E, proj N = 0 →
                let Q := chartGramBilin g p p
                let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
                let H : ℂ → ℝ := fun w => Q N (X (e.symm w) - X a)
                (∀ w ∈ e.target,
                  F (e.symm w) = F a + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ∧
                  ContDiffAt ℝ 2 H 0 ∧ fderiv ℝ H 0 = 0 ∧
                  fderiv ℝ (fderiv ℝ H) 0 = 0 ∧
                  (∃ C > 0, ∀ᶠ w in 𝓝 (0 : ℂ),
                    ‖fderiv ℝ (fderiv ℝ H) w‖ ≤ C * ‖w‖ ^ m) ∧
                  let R := Analysis.complexPowerNormalizedGradient m H
                  R 0 = 0 ∧ ∃ ε > 0, ∃ K > 0,
                    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖R w‖ ≤ K * ‖w‖) ∧
                    (∀ w ∈ Metric.ball (0 : ℂ) ε, w ≠ 0 →
                      DifferentiableAt ℝ R w ∧ ‖fderiv ℝ R w‖ ≤ K) ∧
                    LipschitzOnWith (3 * K).toNNReal R (Metric.ball (0 : ℂ) ε)) ∧
              let Q := chartGramBilin g p p
              let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
              let lift : ℂ → E := fun v => (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
                (fun i => (2 : ℝ) * (v * B a i).re)
              ∃ N : E,
                Q N N = 1 ∧ proj N = 0 ∧
                (∀ v : E, v = lift (proj v) + (Q N v) • N) ∧
                (∀ w ∈ e.target, w ≠ 0 →
                  ∃ eGraph : OpenPartialHomeomorph ℂ ℂ,
                    e.symm w ∈ eGraph.source ∧ eGraph.source ⊆ Metric.ball a r \ {a} ∧
                    (eGraph : ℂ → ℂ) = F ∧
                    ContDiffOn ℝ ∞ (eGraph.symm : ℂ → ℂ) eGraph.target ∧
                    let h : ℂ → ℝ := fun y => Q N (X (eGraph.symm y) - X a)
                    let Hroot : ℂ → ℝ := fun v => Q N (X (e.symm v) - X a)
                    ContDiffOn ℝ ∞ h eGraph.target ∧
                    (∀ y ∈ eGraph.target,
                      X (eGraph.symm y) = X a + lift (y - F a) + h y • N) ∧
                    fderiv ℝ h (F (e.symm w)) =
                      Analysis.complexPowerNormalizedGradient m Hroot w) ∧
                (1 ≤ m →
                  let H : ℂ → ℝ := fun v => Q N (X (e.symm v) - X a)
                  let R := Analysis.complexPowerNormalizedGradient m H
                  ∃ ε > 0, ∃ K > 0,
                    Metric.ball (0 : ℂ) ε ⊆ e.target ∧
                    (∀ w ∈ Metric.ball (0 : ℂ) ε, ‖R w‖ ≤ K * ‖w‖) ∧
                    (∀ w ∈ Metric.ball (0 : ℂ) ε, w ≠ 0 →
                      DifferentiableAt ℝ R w ∧ ‖fderiv ℝ R w‖ ≤ K) ∧
                    LipschitzOnWith (3 * K).toNNReal R (Metric.ball (0 : ℂ) ε) ∧
                    ∀ w ∈ Metric.ball (0 : ℂ) ε, w ≠ 0 →
                      ∃ eGraph : OpenPartialHomeomorph ℂ ℂ,
                        e.symm w ∈ eGraph.source ∧
                        eGraph.source ⊆ Metric.ball a r \ {a} ∧
                        (eGraph : ℂ → ℂ) = F ∧
                        ContDiffOn ℝ ∞ (eGraph.symm : ℂ → ℂ) eGraph.target ∧
                        let h : ℂ → ℝ := fun y => Q N (X (eGraph.symm y) - X a)
                        ContDiffOn ℝ ∞ h eGraph.target ∧
                        (∀ y ∈ eGraph.target,
                          X (eGraph.symm y) = X a + lift (y - F a) + h y • N) ∧
                        fderiv ℝ h (F (e.symm w)) = R w ∧
                        ((fun v : ℂ => fderiv ℝ h
                          (F a + v ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) =ᶠ[𝓝 w] R) ∧
                        fderiv ℝ (fderiv ℝ h) (F (e.symm w)) =
                          (fderiv ℝ R w).comp
                            (ContinuousLinearMap.mul ℝ ℂ ((w ^ m)⁻¹)) ∧
                        ‖fderiv ℝ (fderiv ℝ h) (F (e.symm w))‖ ≤ K / ‖w‖ ^ m) := by
  obtain ⟨m, B, hB, hBne, hfactor, hpositive, hrest⟩ :=
    _root_.DiskRegularity.morrey_branched_coordinate_with_projection_graph_gradient
      hu hγ hd3 ha
  dsimp only at hrest
  obtain ⟨r, δ, hr, hδ, hsub, hchart, hreg, hcenter, hgap, hcover, hcard,
    ρ, hρ, hρr, e, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, hepower, hheight, N, hNN, hN, hsplit, hgraphs⟩ := hrest
  refine ⟨m, B, hB, hBne, hfactor, hpositive, ?_⟩
  dsimp only
  refine ⟨r, δ, hr, hδ, hsub, hchart, hreg, hcenter, hgap, hcover, hcard,
    ρ, hρ, hρr, e, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, hepower, hheight, N, hNN, hN, hsplit, hgraphs, ?_⟩
  intro hm
  let p := diskExtension u a
  let Q := chartGramBilin g p p
  let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (diskExtension u z)
  let H : ℂ → ℝ := fun v => Q N (X (e.symm v) - X a)
  let R := Analysis.complexPowerNormalizedGradient m H
  obtain ⟨hpower, _, _, _, _, _, ε0, hε0, K, hK, hsize, hder, hLip⟩ :=
    hheight hm N hN
  have hsize' : ∀ w ∈ Metric.ball (0 : ℂ) ε0, ‖R w‖ ≤ K * ‖w‖ := hsize
  have hder' : ∀ w ∈ Metric.ball (0 : ℂ) ε0, w ≠ 0 →
      DifferentiableAt ℝ R w ∧ ‖fderiv ℝ R w‖ ≤ K := hder
  have hLip' : LipschitzOnWith (3 * K).toNNReal R (Metric.ball (0 : ℂ) ε0) := hLip
  have hasource : a ∈ e.source := by
    rw [hesource]
    exact Metric.mem_ball_self hρ
  have h0target : (0 : ℂ) ∈ e.target := by
    rw [← hea]
    exact e.map_source hasource
  obtain ⟨s, hs, hstarget⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds h0target)
  let ε := min ε0 s
  have hε : 0 < ε := lt_min hε0 hs
  have hsubε : Metric.ball (0 : ℂ) ε ⊆ Metric.ball (0 : ℂ) ε0 :=
    _root_.Metric.ball_subset_ball (min_le_left ε0 s)
  have htarget : Metric.ball (0 : ℂ) ε ⊆ e.target :=
    (_root_.Metric.ball_subset_ball (min_le_right ε0 s)).trans hstarget
  refine ⟨ε, hε, K, hK, htarget, ?_, ?_, hLip'.mono hsubε, ?_⟩
  · intro w hw
    exact hsize' w (hsubε hw)
  · intro w hw hw0
    exact hder' w (hsubε hw) hw0
  · intro w hw hw0
    obtain ⟨eGraph, hwGraph, hGraphSource, heGraph, heiGraph, hh, hgraph, hgradient⟩ :=
      hgraphs w (htarget hw) hw0
    refine ⟨eGraph, hwGraph, hGraphSource, heGraph, heiGraph, hh, hgraph, hgradient, ?_⟩
    obtain ⟨hnear, _, hsecond, hnorm⟩ :=
      chartLeadingPlaneProjection_graph_second_fderiv_eq_normalized_gradient
        g p (diskExtension u) a (B a) N m e eGraph heGraph hpower hh
        w (htarget hw) hw0 hwGraph
    refine ⟨hnear, hsecond, hnorm.trans ?_⟩
    exact div_le_div_of_nonneg_right (hder' w (hsubε hw) hw0).2
      (pow_nonneg (norm_nonneg w) m)
end

open Set Metric Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold Interval InnerProductSpace ComplexConjugate
  Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry

abbrev morreyNodalFields1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (q : C(closedDisk, M)) (a : ℂ)
    (B : ℂ → Fin (Module.finrank ℝ E) → ℂ)
    (eRoot : OpenPartialHomeomorph ℂ ℂ) (N : E)
    (k : (ℂ → M) → M → (Fin (Module.finrank ℝ E) → ℂ) →
      (ℂ → E) → (ℂ → ℂ) → ℂ → (ℂ → ℝ) → Prop) : Prop :=
  let U : ℂ → M := diskExtension q
  let p := U a
  let b := B a
  let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U z)
  let F : ℂ → ℂ := fun z => chartLeadingPlaneProjection g p (U a) b (X z)
  let c := F a
  let H : ℂ → ℝ := fun v => chartGramBilin g p (U a) N (X (eRoot.symm v) - X a)
  k U p b X F c H

private theorem morreyNodalFields1_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (q : C(closedDisk, M)) (a : ℂ)
    (B : ℂ → Fin (Module.finrank ℝ E) → ℂ)
    (eRoot : OpenPartialHomeomorph ℂ ℂ) (N : E)
    (k : (ℂ → M) → M → (Fin (Module.finrank ℝ E) → ℂ) →
      (ℂ → E) → (ℂ → ℂ) → ℂ → (ℂ → ℝ) → Prop) :
    morreyNodalFields1 g q a B eRoot N k =
      (let U : ℂ → M := diskExtension q
       let p := U a
       let b := B a
       let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U z)
       let F : ℂ → ℂ := fun z => chartLeadingPlaneProjection g p (U a) b (X z)
       let c := F a
       let H : ℂ → ℝ := fun v => chartGramBilin g p (U a) N (X (eRoot.symm v) - X a)
       k U p b X F c H) := rfl

abbrev morreyNodalFields2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (a : ℂ) (p : M)
    (b : Fin (Module.finrank ℝ E) → ℂ) (c : ℂ) (m : ℕ) (H : ℂ → ℝ)
    (k : (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] ℂ) →
      (ℂ → ℂ) → (ℂ → ℂ → ℝ) → Prop) : Prop :=
  let Q := chartGramBilin g p (U a)
  let proj := chartLeadingPlaneProjection g p (U a) b
  let P : ℂ → ℂ := fun w => c + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)
  let W : ℂ → ℂ → ℝ := fun ζ w => H w - H (ζ * w)
  k Q proj P W

private theorem morreyNodalFields2_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (a : ℂ) (p : M)
    (b : Fin (Module.finrank ℝ E) → ℂ) (c : ℂ) (m : ℕ) (H : ℂ → ℝ)
    (k : (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] ℂ) →
      (ℂ → ℂ) → (ℂ → ℂ → ℝ) → Prop) :
    morreyNodalFields2 g U a p b c m H k =
      (let Q := chartGramBilin g p (U a)
       let proj := chartLeadingPlaneProjection g p (U a) b
       let P : ℂ → ℂ := fun w => c + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)
       let W : ℂ → ℂ → ℝ := fun ζ w => H w - H (ζ * w)
       k Q proj P W) := rfl

abbrev morreyNodalScalarTail
    (m : ℕ) (eRoot : OpenPartialHomeomorph ℂ ℂ)
    (H : ℂ → ℝ) (W : ℂ → ℂ → ℝ) : Prop :=
  ContDiffOn ℝ 1 H eRoot.target ∧
  ContDiffOn ℝ ∞ H (eRoot.target \ {0}) ∧
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ball (0 : ℂ) ε ⊆ eRoot.target ∧
    ∀ ζ : ℂ, ζ ^ (m + 1) = 1 →
      ContDiffOn ℝ 2 (W ζ) (ball (0 : ℂ) ε) ∧
      ContDiffOn ℝ ∞ (W ζ) (ball (0 : ℂ) ε \ {0}) ∧
      ∃ eIso : OpenPartialHomeomorph ℂ ℂ,
        0 ∈ eIso.source ∧ eIso.source ⊆ ball (0 : ℂ) ε ∧ eIso 0 = 0 ∧
        ContDiffOn ℝ 1 eIso eIso.source ∧
        ContDiffOn ℝ 1 eIso.symm eIso.target ∧
        (∀ z ∈ eIso.source, 0 < (fderiv ℝ eIso z).det) ∧
        let v : ℂ → ℝ := fun y => W ζ (eIso.symm y)
        v 0 = 0 ∧ fderiv ℝ v 0 = 0 ∧ ContDiffOn ℝ 1 v eIso.target ∧
        (∀ z ∈ eIso.source, v (eIso z) = W ζ z) ∧
        ((∀ᶠ w in 𝓝 (0 : ℂ), W ζ w = 0) ∨
          ∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ⊆ eIso.target ∧
            (∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → fderiv ℝ v z ≠ 0) ∧
            ∃ S : Set ℝ, S.Finite ∧ ∃ Γ : S → ℝ → ℂ,
              (∀ s, Γ s 0 = 0 ∧ ContDiffOn ℝ 1 (Γ s) (Ioo (-ρ) ρ) ∧
                HasDerivAt (Γ s) (Complex.exp (((s : ℝ) : ℂ) * Complex.I)) 0 ∧
                Set.InjOn (Γ s) (Ico 0 ρ) ∧
                ∀ r ∈ Ico 0 ρ, ‖Γ s r‖ = r ∧ v (Γ s r) = 0) ∧
              ∀ z ∈ ball (0 : ℂ) ρ,
                v z = 0 ↔ z = 0 ∨ ∃ s : S, ∃ r ∈ Ioo 0 ρ, z = Γ s r)

private theorem morreyNodalScalarTail_eq
    (m : ℕ) (eRoot : OpenPartialHomeomorph ℂ ℂ)
    (H : ℂ → ℝ) (W : ℂ → ℂ → ℝ) :
    morreyNodalScalarTail m eRoot H W =
      (ContDiffOn ℝ 1 H eRoot.target ∧
       ContDiffOn ℝ ∞ H (eRoot.target \ {0}) ∧
       ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ball (0 : ℂ) ε ⊆ eRoot.target ∧
         ∀ ζ : ℂ, ζ ^ (m + 1) = 1 →
           ContDiffOn ℝ 2 (W ζ) (ball (0 : ℂ) ε) ∧
           ContDiffOn ℝ ∞ (W ζ) (ball (0 : ℂ) ε \ {0}) ∧
           ∃ eIso : OpenPartialHomeomorph ℂ ℂ,
             0 ∈ eIso.source ∧ eIso.source ⊆ ball (0 : ℂ) ε ∧ eIso 0 = 0 ∧
             ContDiffOn ℝ 1 eIso eIso.source ∧
             ContDiffOn ℝ 1 eIso.symm eIso.target ∧
             (∀ z ∈ eIso.source, 0 < (fderiv ℝ eIso z).det) ∧
             let v : ℂ → ℝ := fun y => W ζ (eIso.symm y)
             v 0 = 0 ∧ fderiv ℝ v 0 = 0 ∧ ContDiffOn ℝ 1 v eIso.target ∧
             (∀ z ∈ eIso.source, v (eIso z) = W ζ z) ∧
             ((∀ᶠ w in 𝓝 (0 : ℂ), W ζ w = 0) ∨
               ∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ⊆ eIso.target ∧
                 (∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → fderiv ℝ v z ≠ 0) ∧
                 ∃ S : Set ℝ, S.Finite ∧ ∃ Γ : S → ℝ → ℂ,
                   (∀ s, Γ s 0 = 0 ∧ ContDiffOn ℝ 1 (Γ s) (Ioo (-ρ) ρ) ∧
                     HasDerivAt (Γ s) (Complex.exp (((s : ℝ) : ℂ) * Complex.I)) 0 ∧
                     Set.InjOn (Γ s) (Ico 0 ρ) ∧
                     ∀ r ∈ Ico 0 ρ, ‖Γ s r‖ = r ∧ v (Γ s r) = 0) ∧
                   ∀ z ∈ ball (0 : ℂ) ρ,
                     v z = 0 ↔ z = 0 ∨ ∃ s : S, ∃ r ∈ Ioo 0 ρ, z = Γ s r)) := rfl

private theorem morrey_nodal_scalar_facts
    {P0 P1 P2 P3 P4 P5 P6 : Prop}
    (h : P0 ∧ P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6) :
    P0 ∧ P1 ∧ P3 ∧ P4 ∧ P5 :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

private theorem morrey_nodal_deck_radius_of_scalar_equations
    (m : ℕ) (eRoot : OpenPartialHomeomorph ℂ ℂ)
    (H : ℂ → ℝ) (K : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (bTilde : ℂ → ℂ → ℂ) (cTilde : ℂ → ℂ → ℝ)
    (εP εM C : ℝ)
    (hεP : 0 < εP) (hεP1 : εP ≤ 1) (hεM : 0 < εM) (hC : 0 < C)
    (hεPRoot : ball (0 : ℂ) εP ⊆ eRoot.target)
    (hHsmooth : ContDiffOn ℝ ∞ H (eRoot.target \ {0}))
    (hK : ContDiffOn ℝ 1 K (ball (0 : ℂ) εP))
    (hKstructure : ∀ w ∈ ball (0 : ℂ) εP,
      (K w).IsSymm ∧ (K w).det = 1 ∧
        ∀ v : ℂ, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
          ⟪v, complexPlaneMatrixOperator (K w) v⟫_ℝ ∧
          ⟪v, complexPlaneMatrixOperator (K w) v⟫_ℝ ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2)
    (hPDE : ∀ ζ : ℂ, ζ ^ (m + 1) = 1 →
      (fun w : ℂ => H w - H (ζ * w)) 0 = 0 ∧
      fderiv ℝ (fun w : ℂ => H w - H (ζ * w)) 0 = 0 ∧
      ContDiffOn ℝ 2 (fun w : ℂ => H w - H (ζ * w)) (ball (0 : ℂ) εP) ∧
      (∀ w ∈ ball (0 : ℂ) εP,
        ‖bTilde ζ w‖ ≤ C * ‖w‖ ∧ ‖cTilde ζ w‖ ≤ C * ‖w‖ ^ m) ∧
      ∀ w ∈ ball (0 : ℂ) εP,
        Analysis.planarScalarOperator K
          (fun v => ![(bTilde ζ v).re, (bTilde ζ v).im]) (cTilde ζ)
          (fun v : ℂ => H v - H (ζ * v)) w = 0)
    (hMeas : ∀ ζ : ℂ, ζ ^ (m + 1) = 1 →
      Measurable (fun w : ball (0 : ℂ) εM => bTilde ζ w) ∧
      Measurable (fun w : ball (0 : ℂ) εM => cTilde ζ w)) :
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ball (0 : ℂ) ε ⊆ eRoot.target ∧
    ∀ ζ : ℂ, ζ ^ (m + 1) = 1 →
      ContDiffOn ℝ 2 ((fun w : ℂ => H w - H (ζ * w))) (ball (0 : ℂ) ε) ∧
      ContDiffOn ℝ ∞ ((fun w : ℂ => H w - H (ζ * w))) (ball (0 : ℂ) ε \ {0}) ∧
      ∃ eIso : OpenPartialHomeomorph ℂ ℂ,
        0 ∈ eIso.source ∧ eIso.source ⊆ ball (0 : ℂ) ε ∧ eIso 0 = 0 ∧
        ContDiffOn ℝ 1 eIso eIso.source ∧
        ContDiffOn ℝ 1 eIso.symm eIso.target ∧
        (∀ z ∈ eIso.source, 0 < (fderiv ℝ eIso z).det) ∧
        let v : ℂ → ℝ := fun y => (fun w : ℂ => H w - H (ζ * w)) (eIso.symm y)
        v 0 = 0 ∧ fderiv ℝ v 0 = 0 ∧ ContDiffOn ℝ 1 v eIso.target ∧
        (∀ z ∈ eIso.source, v (eIso z) = (fun w : ℂ => H w - H (ζ * w)) z) ∧
        ((∀ᶠ w in 𝓝 (0 : ℂ), (fun w : ℂ => H w - H (ζ * w)) w = 0) ∨
          ∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ⊆ eIso.target ∧
            (∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → fderiv ℝ v z ≠ 0) ∧
            ∃ S : Set ℝ, S.Finite ∧ ∃ Γ : S → ℝ → ℂ,
              (∀ s, Γ s 0 = 0 ∧ ContDiffOn ℝ 1 (Γ s) (Ioo (-ρ) ρ) ∧
                HasDerivAt (Γ s) (Complex.exp (((s : ℝ) : ℂ) * Complex.I)) 0 ∧
                Set.InjOn (Γ s) (Ico 0 ρ) ∧
                ∀ r ∈ Ico 0 ρ, ‖Γ s r‖ = r ∧ v (Γ s r) = 0) ∧
              ∀ z ∈ ball (0 : ℂ) ρ,
                v z = 0 ↔ z = 0 ∨ ∃ s : S, ∃ r ∈ Ioo 0 ρ, z = Γ s r) := by
  classical
  let W : ℂ → ℂ → ℝ := fun ζ w => H w - H (ζ * w)
  let ε : ℝ := min εP εM
  have hε : 0 < ε := lt_min hεP hεM
  have hεPsub : ball (0 : ℂ) ε ⊆ ball (0 : ℂ) εP :=
    _root_.Metric.ball_subset_ball (min_le_left _ _)
  have hεMsub : ball (0 : ℂ) ε ⊆ ball (0 : ℂ) εM :=
    _root_.Metric.ball_subset_ball (min_le_right _ _)
  have hεRoot : ball (0 : ℂ) ε ⊆ eRoot.target := hεPsub.trans hεPRoot
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans hεP1
  refine ⟨ε, hε, hε1, hεRoot, ?_⟩
  intro ζ hζ
  obtain ⟨hW0, hDW0, hW, hbounds, hpde⟩ := hPDE ζ hζ
  obtain ⟨hbmeas, hcmeas⟩ := hMeas ζ hζ
  have hbmeas' : Measurable (fun w : ball (0 : ℂ) ε => bTilde ζ w) :=
    hbmeas.comp (measurable_inclusion hεMsub)
  have hcmeas' : Measurable (fun w : ball (0 : ℂ) ε => cTilde ζ w) :=
    hcmeas.comp (measurable_inclusion hεMsub)
  let beta : ℂ → Fin 2 → ℝ := fun w => ![(bTilde ζ w).re, (bTilde ζ w).im]
  have hbeta : ∀ j, Measurable (fun w : ball (0 : ℂ) ε => beta w j) := by
    intro j
    fin_cases j
    · exact Complex.continuous_re.measurable.comp hbmeas'
    · exact Complex.continuous_im.measurable.comp hbmeas'
  have hnorm (w : ℂ) (hw : w ∈ ball (0 : ℂ) ε) : ‖w‖ ≤ 1 := by
    have hw' : ‖w‖ < ε := by simpa only [mem_ball, dist_zero_right] using hw
    exact hw'.le.trans hε1
  have hbBound (w : ℂ) (hw : w ∈ ball (0 : ℂ) ε) : ‖bTilde ζ w‖ ≤ C := by
    calc
      ‖bTilde ζ w‖ ≤ C * ‖w‖ := (hbounds w (hεPsub hw)).1
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (hnorm w hw) hC.le
      _ = C := mul_one C
  have hbetaBound : ∀ w ∈ ball (0 : ℂ) ε, ∀ j, |beta w j| ≤ C := by
    intro w hw j
    fin_cases j
    · exact (Complex.abs_re_le_norm (bTilde ζ w)).trans (hbBound w hw)
    · exact (Complex.abs_im_le_norm (bTilde ζ w)).trans (hbBound w hw)
  have hcBound (w : ℂ) (hw : w ∈ ball (0 : ℂ) ε) : |cTilde ζ w| ≤ C := by
    calc
      |cTilde ζ w| = ‖cTilde ζ w‖ := (Real.norm_eq_abs _).symm
      _ ≤ C * ‖w‖ ^ m := (hbounds w (hεPsub hw)).2
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (norm_nonneg w) (hnorm w hw)) hC.le
      _ = C := mul_one C
  have hζnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ (by omega)
  have hζ0 : ζ ≠ 0 := by
    intro hz
    simp [hz] at hζ
  have hrot (w : ℂ) (hw : w ∈ ball (0 : ℂ) ε \ {0}) :
      ζ * w ∈ eRoot.target \ {0} := by
    refine ⟨hεRoot ?_, ?_⟩
    · simpa only [mem_ball, dist_zero_right, norm_mul, hζnorm, one_mul] using hw.1
    · simp only [mem_singleton_iff] at hw ⊢
      exact mul_ne_zero hζ0 hw.2
  have hWsmooth : ContDiffOn ℝ ∞ (W ζ) (ball (0 : ℂ) ε \ {0}) :=
    (hHsmooth.mono (fun w hw => by exact ⟨hεRoot hw.1, hw.2⟩)).sub
      (hHsmooth.comp (contDiffOn_const.mul contDiffOn_id) hrot)
  obtain ⟨eIso, he0, heBall, hezero, heC1, heiC1, hedet,
      hv0, hDv0, hv, hsame, hnodal⟩ :=
    MinimalSurface.Plateau.Regularity.exists_branch_deck_c1_nodal_chart isOpen_ball (mem_ball_self hε)
      K beta (cTilde ζ) (W ζ) (hK.mono hεPsub)
      (fun w hw => (hKstructure w (hεPsub hw)).1)
      (fun w hw => (hKstructure w (hεPsub hw)).2.1)
      (fun w hw v => ((hKstructure w (hεPsub hw)).2.2 v).1)
      (hW.mono hεPsub) hW0 hDW0 (fun w hw => hpde w (hεPsub hw))
      hbeta hcmeas' hC.le hC.le hbetaBound hcBound
  refine ⟨hW.mono hεPsub, hWsmooth, eIso, he0, heBall, hezero, heC1, heiC1,
    hedet, hv0, hDv0, hv, hsame, ?_⟩
  rcases hnodal with hzero | hnodal
  · left
    have heTendsto : Tendsto eIso (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa only [hezero] using (eIso.continuousAt he0).tendsto
    have hzeroPull : ∀ᶠ w in 𝓝 (0 : ℂ), W ζ (eIso.symm (eIso w)) = 0 :=
      heTendsto.eventually hzero
    filter_upwards [hzeroPull, eIso.open_source.mem_nhds he0] with w hw hws
    simpa only [eIso.left_inv hws] using hw
  · exact Or.inr hnodal

private theorem morrey_nodal_scalar_tail_of_projection_graph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconformal : ∀ z ∈ s, DiskMapConformalAt g U z)
    (htension : ∀ z ∈ s, diskMapTension g U z = 0)
    {a : ℂ} {p : M} (has : a ∈ s)
    (hchart : ∀ z ∈ s, U z ∈ (chartAt E p).source)
    {b : Fin (Module.finrank ℝ E) → ℂ} (hb : b ≠ 0)
    (hnull : (∑ i, ∑ j, (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g p (U a) i j : ℂ) * b i * b j) = 0)
    (N : E) (hunit : chartGramBilin g p (U a) N N = 1)
    (hprojN : chartLeadingPlaneProjection g p (U a) b N = 0)
    (hsplit : ∀ v : E,
      v = (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
          (fun i => (2 : ℝ) *
            (chartLeadingPlaneProjection g p (U a) b v * b i).re) +
        (chartGramBilin g p (U a) N v) • N)
    (L : ℂ →L[ℝ] E)
    (hL : ∀ v, L v = (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
      (fun i => (2 : ℝ) * (v * b i).re))
    {m : ℕ} (hm : 1 ≤ m) (eRoot : OpenPartialHomeomorph ℂ ℂ)
    (he0 : (0 : ℂ) ∈ eRoot.target)
    (hgraphs : ∀ w ∈ eRoot.target, w ≠ 0 →
      ∃ eGraph : OpenPartialHomeomorph ℂ ℂ,
        eRoot.symm w ∈ eGraph.source ∧ eGraph.source ⊆ s ∧
        (eGraph : ℂ → ℂ) = (fun z => chartLeadingPlaneProjection g p (U a) b
          (extChartAt 𝓘(ℝ, E) p (U z))) ∧
        ContDiffOn ℝ ∞ eGraph.symm eGraph.target)
    (hpower : ∀ v ∈ eRoot.target,
      chartLeadingPlaneProjection g p (U a) b (extChartAt 𝓘(ℝ, E) p (U (eRoot.symm v))) =
        chartLeadingPlaneProjection g p (U a) b (extChartAt 𝓘(ℝ, E) p (U a)) +
          v ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) :
    let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U z)
    let H : ℂ → ℝ := fun v => chartGramBilin g p (U a) N (X (eRoot.symm v) - X a)
    ContDiffAt ℝ 2 H 0 → H 0 = 0 → fderiv ℝ H 0 = 0 →
    fderiv ℝ (fderiv ℝ H) 0 = 0 →
    (∃ C > 0, ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖fderiv ℝ (fderiv ℝ H) w‖ ≤ C * ‖w‖ ^ m) →
    ContDiffOn ℝ 1 H eRoot.target →
    ContDiffOn ℝ ∞ H (eRoot.target \ {0}) →
    morreyNodalScalarTail m eRoot H (fun ζ w => H w - H (ζ * w)) := by
  classical
  intro X H hH hH0 hDH hDDH hHess hHroot hHsmooth
  let F : ℂ → ℂ := fun z => chartLeadingPlaneProjection g p (U a) b (X z)
  let c := F a
  have hWeak := chartLeadingPlaneProjection_root_pair_weak_equation g hs
    hU hconformal htension has hchart hb hnull N hunit hprojN hsplit
    L hL hm eRoot he0 hgraphs hpower hH hH0 hDH hDDH hHess
  obtain ⟨εP, C, hWeakTail⟩ := hWeak
  have hMeas := chartLeadingPlaneProjection_root_lower_terms_measurable g
    (hchart a has) hb hnull hprojN hunit L hL c hm hH hH0 hDH hHess
  obtain ⟨εM, hMeasTail⟩ := hMeas
  have hPDEscalar (ζ : ℂ) (hζ : ζ ^ (m + 1) = 1) :=
    morrey_nodal_scalar_facts (hWeakTail.2.2.2.2.2.2.2 ζ hζ)
  have hRadius := morrey_nodal_deck_radius_of_scalar_equations m eRoot H _ _ _
    εP εM C hWeakTail.1 hWeakTail.2.1 hMeasTail.1 hWeakTail.2.2.1
    hWeakTail.2.2.2.1 hHsmooth hWeakTail.2.2.2.2.2.1
    hWeakTail.2.2.2.2.2.2.1 hPDEscalar hMeasTail.2.2
  exact ⟨hHroot, hHsmooth, hRadius⟩

theorem IsMorreyDisk.exists_branched_deck_nodal_chart_of_not_injective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {q : C(closedDisk, M)} (hq : IsMorreyDisk g γ q)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) (hd3 : Module.finrank ℝ E = 3)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hbranch : ¬ Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) a)) :
    ∃ (m : ℕ) (B : ℂ → Fin (Module.finrank ℝ E) → ℂ)
      (eRoot : OpenPartialHomeomorph ℂ ℂ) (N : E) (L : ℂ →L[ℝ] E),
      1 ≤ m ∧ ContDiffAt ℝ 1 B a ∧ B a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a,
        (fun i => chartComplexGradient (E := E)
          (diskExtension q a) (diskExtension q) i z) = (z - a) ^ m • B z) ∧
      morreyNodalFields1 g q a B eRoot N (fun U p b _X F c H =>
        morreyNodalFields2 g U a p b c m H (fun Q proj P W =>
          a ∈ eRoot.source ∧ eRoot a = 0 ∧ eRoot.source ⊆ ball (0 : ℂ) 1 ∧
            HasFDerivAt (eRoot : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) a ∧
            ContDiffOn ℝ 1 (eRoot : ℂ → ℂ) eRoot.source ∧
            ContDiffOn ℝ 1 (eRoot.symm : ℂ → ℂ) eRoot.target ∧
            ContDiffOn ℝ ∞ (eRoot : ℂ → ℂ) (eRoot.source \ {a}) ∧
            ContDiffOn ℝ ∞ (eRoot.symm : ℂ → ℂ) (eRoot.target \ {0}) ∧
            (∀ z ∈ eRoot.source, U z ∈ (chartAt E p).source) ∧
            (∀ z ∈ eRoot.source, z ≠ a → (fderiv ℝ F z).IsInvertible) ∧
            (∀ w ∈ eRoot.target, F (eRoot.symm w) = P w) ∧
            Q N N = 1 ∧ proj N = 0 ∧
            (∀ v : E, v = L (proj v) + (Q N v) • N) ∧
            (∀ v, L v = (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
              (fun i => (2 : ℝ) * (v * b i).re)) ∧
          morreyNodalScalarTail m eRoot H W)) := by
  classical
  obtain ⟨m, B, hB, hBne, hfactor, hpositive, hrest⟩ :=
    DiskRegularity.morrey_branched_coordinate_with_projection_graph_hessian_bound
      hq hγ hd3 ha
  have hm : 1 ≤ m := hpositive hbranch
  obtain ⟨r, δ, hr, _hδ, hsub, hchart, hreg, _hcenter, _hgap, _hcover, _hcard,
    ρ, hρ, hρr, eRoot, hesource, he, hea, hederiv, heC1, heiC1,
    heSmooth, heiSmooth, _hepower, hheight, N, hNN, hN, hsplit, hgraphs, _hgraphHessian⟩ := hrest
  let L : ℂ →L[ℝ] E := (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (2 : ℝ) •
      Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (B a i)))
  have hL (v : ℂ) : L v = (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
      (fun i => (2 : ℝ) * (v * B a i).re) := by
    exact congrArg (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm (funext fun i =>
      congrArg (fun z : ℂ => (2 : ℝ) * z.re) (mul_comm (B a i) v))
  refine ⟨m, B, eRoot, N, L, hm, hB, hBne, hfactor, ?_⟩
  let U : ℂ → M := diskExtension q
  let p := U a
  let b := B a
  let X : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U z)
  let F : ℂ → ℂ := fun z => chartLeadingPlaneProjection g p (U a) b (X z)
  let c := F a
  let H : ℂ → ℝ := fun v => chartGramBilin g p (U a) N (X (eRoot.symm v) - X a)
  let Q := chartGramBilin g p (U a)
  let proj := chartLeadingPlaneProjection g p (U a) b
  let P : ℂ → ℂ := fun w => c + w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)
  let W : ℂ → ℂ → ℝ := fun ζ w => H w - H (ζ * w)
  have hae : a ∈ eRoot.source := by rw [hesource]; exact mem_ball_self hρ
  have hrootBall : eRoot.source ⊆ ball a r := by
    rw [hesource]
    exact _root_.Metric.ball_subset_ball hρr.le
  have hrootClosed : eRoot.source ⊆ closedBall a r :=
    hrootBall.trans ball_subset_closedBall
  have hrootInterior : eRoot.source ⊆ ball (0 : ℂ) 1 := hrootClosed.trans hsub
  have heD : HasFDerivAt (eRoot : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) a := by
    rw [he]
    exact hederiv
  obtain ⟨hpower, hH, hDH, hDDH, hHess, _hgradientBounds⟩ := hheight hm N hN
  have hLsplit (v : E) : v = L (proj v) + (Q N v) • N := by
    rw [hL]
    exact hsplit v
  have h0target : (0 : ℂ) ∈ eRoot.target := by
    rw [← hea]
    exact eRoot.map_source hae
  have hinv0 : eRoot.symm 0 = a := by
    rw [← hea]
    exact eRoot.left_inv hae
  have hH0 : H 0 = 0 := by
    change Q N (X (eRoot.symm 0) - X a) = 0
    rw [hinv0, sub_self, map_zero]
  have hnull : (∑ i, ∑ j, (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g p (U a) i j : ℂ) * b i * b j) = 0 :=
    chartComplexGradient_leading_isotropic g isOpen_ball
      (hq.smoothInterior.of_le (by simp)) hq.conformal ha (mem_chart_source E p)
      hB.continuousAt hfactor
  have hsInterior : ball a r ⊆ ball (0 : ℂ) 1 := ball_subset_closedBall.trans hsub
  have hgraphData : ∀ w ∈ eRoot.target, w ≠ 0 →
      ∃ eGraph : OpenPartialHomeomorph ℂ ℂ,
        eRoot.symm w ∈ eGraph.source ∧ eGraph.source ⊆ ball a r ∧
        (eGraph : ℂ → ℂ) = F ∧ ContDiffOn ℝ ∞ eGraph.symm eGraph.target := by
    intro w hw hw0
    obtain ⟨eGraph, hwGraph, hGraphSource, heGraph, heiGraph, _hGraphData⟩ :=
      hgraphs w hw hw0
    exact ⟨eGraph, hwGraph, fun z hz => (hGraphSource hz).1, heGraph, heiGraph⟩
  have hXsmooth : ContDiffOn ℝ ∞ X eRoot.source := by
    intro z hz
    have hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U z :=
      hq.smoothInterior.contMDiffAt (isOpen_ball.mem_nhds (hrootInterior hz))
    have hc := contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞)
      (hchart z (hrootClosed hz))
    exact ((hc.comp z hU).contDiffAt).contDiffWithinAt
  have hHroot : ContDiffOn ℝ 1 H eRoot.target :=
    (Q N).contDiff.comp_contDiffOn
      (((hXsmooth.of_le (by simp)).comp heiC1
        (fun w hw => eRoot.map_target hw)).sub contDiffOn_const)
  have hHsmooth : ContDiffOn ℝ ∞ H (eRoot.target \ {0}) :=
    (Q N).contDiff.comp_contDiffOn
      ((hXsmooth.comp heiSmooth
        (fun w hw => eRoot.map_target hw.1)).sub contDiffOn_const)
  refine ⟨hae, hea, hrootInterior, heD, heC1, heiC1, heSmooth, heiSmooth,
    (fun z hz => hchart z (hrootClosed hz)),
    (fun z hz hza => hreg z (hrootClosed hz) hza), hpower, hNN, hN, hLsplit, hL, ?_⟩
  have hScalar := morrey_nodal_scalar_tail_of_projection_graph g isOpen_ball
    (hq.smoothInterior.mono hsInterior)
    (fun z hz => hq.conformal z (hsInterior hz))
    (fun z hz => hq.harmonic z (hsInterior hz)) (mem_ball_self hr)
    (fun z hz => hchart z (ball_subset_closedBall hz)) hBne hnull N hNN hN hsplit
    L hL hm eRoot h0target hgraphData hpower hH hH0 hDH hDDH hHess
    hHroot hHsmooth
  exact hScalar

end DifferentialGeometry.Geometry

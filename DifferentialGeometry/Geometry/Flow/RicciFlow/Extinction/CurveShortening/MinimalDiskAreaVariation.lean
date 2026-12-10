module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Analysis.Calculus.RightSlope

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty

def MinimalDiskAreaVariation (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → ContinuousFreeLoop M) : Prop :=
  ∀ t ∈ Ico a b, ∃ (u : DifferentialGeometry.Geometry.Measure.DiskCompetitor (B.family.metric t) (γ t))
      (φ : ℝ → M → M),
    DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.1.map = DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ∧
    (∀ x : M, φ 0 x = x) ∧
    (∀ h : ℝ, Continuous (φ h)) ∧
    (∀ h : ℝ, 0 < h → t + h ≤ b →
      ∀ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, φ h (γ t θ) = γ (t + h) θ) ∧
    (∀ h : ℝ, 0 < h → t + h ≤ b → ∃ L : ℝ≥0,
      ∀ x y : M, riemannianEDistOf (B.family.metric (t + h)) (φ h x) (φ h y) ≤
        (L : ℝ≥0∞) * riemannianEDistOf (B.family.metric t) x y) ∧
    ∃ c : ℝ, c ≤ -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t *
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
        (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t ∧
      Tendsto (fun h : ℝ =>
        (DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric (t + h)) (fun z : DifferentialGeometry.Geometry.Measure.Disk => φ h (u.1.map z)) -
          DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.1.map) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 c)

omit hBoundary hCompact hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_embedded_area_of_minimalDiskAreaVariation
    (B : RicciBackground (I := I) (M := M) D a b) (γ : ℝ → ContinuousFreeLoop M)
    (hvar : MinimalDiskAreaVariation (I := I) (M := M) B γ) :
    ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (t + h) -
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t) / h ≤
        -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
          (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
  intro t ht ε hε
  obtain ⟨u, φ, harea, hid, hcont, htraj, hlip, c, hc, htend⟩ := hvar t ht
  have htb : t < b := ht.2
  let F : ℝ → ℝ := fun s => DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s
  let A : ℝ → ℝ := fun s =>
    if s ≤ b then
      DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric s) (fun z : DifferentialGeometry.Geometry.Measure.Disk => φ (s - t) (u.1.map z))
    else F s
  have hF : F t = A t := by
    have htle : t ≤ b := htb.le
    dsimp only [F, A]
    rw [ite_eq_left htle]
    simp only [sub_self, hid]
    exact harea.symm
  have hcomp : ∀ h > 0, F (t + h) ≤ A (t + h) := by
    intro h hpos
    by_cases hb : t + h ≤ b
    · have hle : F (t + h) ≤
          DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric (t + h)) (fun z : DifferentialGeometry.Geometry.Measure.Disk => φ h (u.1.map z)) := by
        obtain ⟨L, hL⟩ := hlip h hpos hb
        let f : C(M, M) := ⟨φ h, hcont h⟩
        let hv : DifferentialGeometry.Geometry.Measure.DiskCompetitor (B.family.metric (t + h)) (γ (t + h)) :=
          ⟨{ map := f.comp u.1.map
             isLipschitz := by
               obtain ⟨V, hV⟩ := u.1.isLipschitz
               refine ⟨L * V, fun z w => ?_⟩
               exact (hL (u.1.map z) (u.1.map w)).trans (by
                 simpa only [ENNReal.coe_mul, mul_assoc] using
                   mul_le_mul' (le_refl (L : ℝ≥0∞)) (hV z w)) },
            fun θ => by
              rw [ContinuousMap.comp_apply, u.2 θ]
              exact htraj h hpos hb θ⟩
        have hmem : DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric (t + h))
            (fun z : DifferentialGeometry.Geometry.Measure.Disk => φ h (u.1.map z))
            ∈ DifferentialGeometry.Geometry.Measure.Area.competitorAreas (B.family.metric (t + h)) (γ (t + h)) :=
          ⟨hv, by
            simp only [hv, f]
            congr 1⟩
        exact csInf_le (DifferentialGeometry.Geometry.Measure.Area.competitorAreas_bddBelow _ _) hmem
      simpa only [F, A, ite_eq_left hb, add_sub_cancel_left] using hle
    · simp only [F, A, ite_eq_right hb]
      exact le_rfl
  have htendA : Tendsto (fun h : ℝ => (A (t + h) - A t) / h) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have hEq : (fun h : ℝ =>
        (DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric (t + h)) (fun z : DifferentialGeometry.Geometry.Measure.Disk => φ h (u.1.map z)) -
          DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.1.map) / h) =ᶠ[𝓝 (0 : ℝ)]
        fun h : ℝ => (A (t + h) - A t) / h := by
      filter_upwards [Iio_mem_nhds (sub_pos.mpr htb)] with h hh
      have hhlt : h < b - t := hh
      have hh' : t + h ≤ b := by linarith only [hhlt]
      have htle : t ≤ b := htb.le
      have hA1 : A (t + h) =
          DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric (t + h)) (fun z : DifferentialGeometry.Geometry.Measure.Disk => φ h (u.1.map z)) := by
        dsimp only [A]
        rw [ite_eq_left hh']
        simp only [add_sub_cancel_left]
      have hA0 : A t = DifferentialGeometry.Geometry.Measure.diskArea (B.family.metric t) u.1.map := by
        dsimp only [A]
        rw [ite_eq_left htle]
        simp only [sub_self, hid]
      rw [hA1, hA0]
    exact htend.congr' (hEq.filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ, hδpos, hδ⟩ :=
    DifferentialGeometry.Analysis.upperRightSlope_le_of_le_competitor hF hcomp htendA ε hε
  refine ⟨δ, hδpos, ?_⟩
  intro h hh hb
  have h1 : (F (t + h) - F t) / h ≤ c + ε := hδ h hh
  have h2 : c + ε ≤ -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t *
      DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
      (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
    linarith only [hc]
  simpa only [F] using h1.trans h2

omit hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_immersed_area_of_continuousOn_leastArea_of_minimalDiskAreaVariation
    (B : RicciBackground (I := I) (M := M) D a b) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hA : ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b))
    (hvar : MinimalDiskAreaVariation (I := I) (M := M) B γ) :
    ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ (t + h) -
            DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t / 2 +
            (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) :=
  rfs_csf_immersed_area_of_continuousOn_leastArea_of_slope B γ hγ hi hA
    (rfs_csf_embedded_area_of_minimalDiskAreaVariation B γ hvar)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.Width.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ComponentFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ClassWidth
public import DifferentialGeometry.Geometry.MinimalSurface.Width.SurgeryWidthEvolution
public import DifferentialGeometry.Analysis.ODE.Comparison.WeightedComparison
public import DifferentialGeometry.Geometry.Measure.Area.EssentialFamily

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Connection

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
namespace DifferentialGeometry.RicciFlow.Extinction.Families
open DifferentialGeometry.Topology.Manifold.Background CurveShortening
section CanonicalSlab

universe v
variable {M : Type v} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem canonicalWidth_smooth_on_regular_slab
    (B : RicciBackground (I := ThreeModel) (M := M) D a b)
    (o : TangentOrientationSection M) :
    ContinuousOn (fun t => DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth (B.family.metric t) o) (Icc a b) ∧
      (∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
        ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ b →
          (DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth (B.family.metric (t + h)) o -
            DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth (B.family.metric t) o) / h ≤
            -2 * Real.pi - halfScalarMinimum B.family t *
              DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth (B.family.metric t) o + epsilon) ∧
      ∀ t ∈ Icc a b, ∀ v ∈ Ioc t b,
        0 < 2 * Real.pi * (∫ u in t..v, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family t u) ∧
        2 * Real.pi * (∫ u in t..v, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family t u) ≤
          DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth (B.family.metric t) o := by
  simpa only [DifferentialGeometry.Geometry.MinimalSurface.Width.canonicalWidth] using rfs_smooth_class_width B
    (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) (Topology.positiveFreeContractibleClass o)
    (DifferentialGeometry.Geometry.Measure.Area.isEssentialFamilyClass_of_pi2_zero
      (fun q => (Topology.ThreeManifold.rfs_homotopy_groups q).1)
      (Topology.positiveFreeContractibleClass o)
      (fun q => Topology.positiveFreeContractibleClass_nontrivial o q))

end CanonicalSlab

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}

theorem incoming_component_solution (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier) :
    ∃ F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := (P.component c).Carrier),
      DifferentialGeometry.RicciFlow.IsSolutionOn F (Analysis.TimeInterval.RealTimeInterval.closedOpen a b G.lt) ∧
      (∀ t ∈ Ico a b, F.metric t = P.componentMetric (G.flow.metric t) c) ∧
      (∀ t ∈ Ico a b, ∀ x : (P.component c).Carrier,
        F.scalar t x = G.flow.scalar t x.1) ∧
      (∀ u ∈ Ioo a b, ∀ v ∈ Ioo u b,
        ∃ B : RicciBackground (I := ThreeModel) (M := (P.component c).Carrier)
            (Analysis.TimeInterval.RealTimeInterval.closedOpen a b G.lt) u v,
          B.family = F) := by
  let : ConnectedSpace (P.component c).Carrier := P.component_connected c
  obtain ⟨F, hF, hmetric, hscalar⟩ := incoming_component_native_solution G c
  refine ⟨F, hF, hmetric, hscalar, ?_⟩
  intro u hu v hv
  have hreg : Icc u v ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen a b G.lt).regular := by
    intro t ht
    exact ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
  obtain ⟨B, hB, _⟩ := rfs_csf_background F hF hv.1 hreg
  exact ⟨B, hB⟩

theorem component_covDerivAlong (g : P.Metric) (c : ConnectedComponents P.Carrier)
    (gamma : ℝ → (P.component c).Carrier)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ gamma)
    (V : (r : ℝ) → TangentSpace ThreeModel (gamma r))
    (r : ℝ) :
    (show TangentSpace ThreeModel (gamma r).1 from
      covDerivAlong (P.componentMetric g c) gamma V r) =
      covDerivAlong g (fun s => (gamma s).1)
        (fun s => (show TangentSpace ThreeModel (gamma s).1 from V s)) r := by
  exact covDerivAlong_restrictOpen g (P.componentOpen c) gamma V r hgamma.continuous.continuousAt

theorem componentHalfScalar_continuousOn {D : Analysis.TimeInterval.RealTimeInterval}
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (hF : DifferentialGeometry.RicciFlow.IsSolutionOn F D)
    (c : ConnectedComponents P.Carrier) :
    ContinuousOn (componentHalfScalar P F c) D.carrier := by
  have hraw : ContinuousOn (fun p : ℝ × P.Carrier => F.scalar p.1 p.2)
      (D.carrier ×ˢ (univ : Set P.Carrier)) := by
    simpa only [] using hF.scalarCont
  have hmap : Continuous (fun p : D.carrier × (P.component c).Carrier =>
      ((p.1 : ℝ), p.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hscalar : Continuous (fun p : D.carrier × (P.component c).Carrier =>
      F.scalar p.1 p.2.1) :=
    hraw.comp_continuous
      (f := fun p : D.carrier × (P.component c).Carrier => ((p.1 : ℝ), p.2.1))
      hmap (fun p => ⟨p.1.property, mem_univ _⟩)
  have hmin : Continuous (fun t : D.carrier => componentHalfScalar P F c t) := by
    have hc : Continuous (fun t : D.carrier =>
        sInf ((fun x : (P.component c).Carrier => F.scalar t x.1) '' univ)) :=
      (isCompact_univ : IsCompact (univ : Set (P.component c).Carrier)).continuous_sInf
        (f := fun (t : D.carrier) (x : (P.component c).Carrier) => F.scalar t x.1) hscalar
    simpa only [image_univ, componentHalfScalar] using hc.div_const (2 : ℝ)
  exact continuousOn_iff_continuous_domRestrict.mpr hmin

theorem incoming_component_continuity (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ContinuousOn (componentHalfScalar P G.flow c) (Ico a b) ∧
      ContinuousOn (fun t => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) (Ico a b) := by
  exact ⟨componentHalfScalar_continuousOn G.flow G.equation c,
    DifferentialGeometry.Geometry.MinimalSurface.Width.continuousOn_componentWidth_metricFamily P
      (Analysis.TimeInterval.RealTimeInterval.closedOpen a b G.lt) G.flow.metric G.equation.smoothMetric c hSC⟩

theorem incoming_component_integrated_width (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ∀ s ∈ Ico a b, ∀ t ∈ Ico s b,
      0 ≤ DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ∧
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ≤
        componentAffine P G.flow c s t
          (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric s) c hSC) ∧
      componentFactor P G.flow c s t *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ≤
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, componentFactor P G.flow c s r := by
  let := P.component_connected c
  let := hSC
  obtain ⟨F, _hF, hmetric, hscalar, hbackground⟩ := incoming_component_solution G c
  have hrho (r : ℝ) (hr : r ∈ Ico a b) :
      halfScalarMinimum F r = componentHalfScalar P G.flow c r := by
    change sInf (range (F.scalar r)) / 2 =
      sInf (range (fun x : (P.component c).Carrier => G.flow.scalar r x.1)) / 2
    rw [show F.scalar r =
      (fun x : (P.component c).Carrier => G.flow.scalar r x.1) from
        funext (hscalar r hr)]
  have hwidth (r : ℝ) (hr : r ∈ Ico a b) :
      DifferentialGeometry.Geometry.MinimalSurface.Width.classWidth (F.metric r) (Topology.positiveFreeContractibleClass (P.component c).orientation) =
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric r) c hSC := by
    rw [hmetric r hr]
    rfl
  have hfactor {s t : ℝ} (hs : s ∈ Ico a b) (ht : t ∈ Ico s b) :
      DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor F s t = componentFactor P G.flow c s t := by
    have hexp : DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor F s t =
        Real.exp (∫ r in s..t, halfScalarMinimum F r) := by
      unfold DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor halfScalarMinimum
      rw [intervalIntegral.integral_div]
      congr 1
      ring
    rw [hexp]
    unfold componentFactor
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    exact hrho r ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hinterior {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo s b) :
      componentFactor P G.flow c s t *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ≤
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, componentFactor P G.flow c s r := by
    obtain ⟨B, hB⟩ := hbackground s hs t ht
    have hess : DifferentialGeometry.Geometry.Measure.Area.IsEssentialFamilyClass (Topology.positiveFreeContractibleClass (P.component c).orientation) :=
      DifferentialGeometry.Geometry.Measure.Area.isEssentialFamilyClass_of_pi2_zero
        (fun q => (Topology.ThreeManifold.rfs_homotopy_groups q).1)
        (Topology.positiveFreeContractibleClass (P.component c).orientation)
        (fun q => Topology.positiveFreeContractibleClass_nontrivial (P.component c).orientation q)
    have h := (rfs_integrated_class_width B (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
      (Topology.positiveFreeContractibleClass (P.component c).orientation) hess
      s ⟨le_rfl, ht.1.le⟩ t ⟨ht.1.le, le_rfl⟩).2.2
    rw [hB] at h
    have hs' : s ∈ Ico a b := ⟨hs.1.le, hs.2⟩
    have ht' : t ∈ Ico a b := ⟨hs.1.le.trans ht.1.le, ht.2⟩
    rw [hwidth s hs', hwidth t ht', hfactor hs' ⟨ht.1.le, ht.2⟩] at h
    have hJ : (∫ r in s..t, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor F s r) =
        ∫ r in s..t, componentFactor P G.flow c s r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht.1.le] at hr
      exact hfactor hs' ⟨hr.1, hr.2.trans_lt ht.2⟩
    rwa [hJ] at h
  obtain ⟨hrho_cont, hwidth_cont⟩ := incoming_component_continuity G c hSC
  intro s hs t ht
  have hnonneg := DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth_nonneg P (G.flow.metric t) c hSC
  have hbound : componentFactor P G.flow c s t *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ≤
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, componentFactor P G.flow c s r := by
    rcases eq_or_lt_of_le ht.1 with rfl | hst
    · simp only [componentFactor, intervalIntegral.integral_same, Real.exp_zero,
        one_mul, mul_zero, sub_zero, le_refl]
    · apply Analysis.exp_integral_mul_le_of_forall_subinterval hst
        (hrho_cont.mono (fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩))
        (hwidth_cont.mono (fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩))
      intro u hu v hv
      exact hinterior ⟨hs.1.trans_lt hu.1, hu.2.trans ht.2⟩
        ⟨hv.1, hv.2.trans ht.2⟩
  refine ⟨hnonneg, ?_, hbound⟩
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hbound

theorem componentFactor_continuousOn
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) {l r s : ℝ}
    (hf : ContinuousOn (componentHalfScalar P F c) (Icc l r)) (hs : s ∈ Icc l r) :
    ContinuousOn (componentFactor P F c s) (Icc l r) := by
  intro t ht
  exact ((Analysis.intervalIntegral_hasDerivWithinAt hf hs ht).exp).continuousWithinAt

theorem componentAffine_hasDerivWithinAt
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) {l r s t : ℝ}
    (hf : ContinuousOn (componentHalfScalar P F c) (Icc l r))
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (z : ℝ) :
    HasDerivWithinAt (fun v => componentAffine P F c s v z)
      (-2 * Real.pi - componentHalfScalar P F c t * componentAffine P F c s t z)
      (Icc l r) t := by
  simpa only [componentAffine, componentFactor, affineComparisonMap, affineComparisonFactor]
    using affineComparisonMap_hasDerivWithinAt (rho := componentHalfScalar P F c) hf hs ht z

theorem incoming_component_smooth_width (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ContinuousOn (fun t => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) (Ico a b) ∧
      (∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
        ∀ h ∈ Ioo (0 : ℝ) delta, t + h < b →
          (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric (t + h)) c hSC -
            DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) / h ≤
            -2 * Real.pi - componentHalfScalar P G.flow c t *
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC + epsilon) ∧
      ∀ t ∈ Ico a b, ∀ v ∈ Ioo t b,
        0 < 2 * Real.pi * (∫ r in t..v, componentFactor P G.flow c t r) ∧
        2 * Real.pi * (∫ r in t..v, componentFactor P G.flow c t r) ≤
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC := by
  obtain ⟨hrho, hw⟩ := incoming_component_continuity G c hSC
  have hcmp := incoming_component_integrated_width G c hSC
  have hself (s z : ℝ) : componentAffine P G.flow c s s z = z := by
    simp only [componentAffine, componentFactor, intervalIntegral.integral_same,
      Real.exp_zero, inv_one, one_mul, mul_zero, sub_zero]
  refine ⟨hw, ?_, ?_⟩
  · intro t ht epsilon hepsilon
    let v := (t + b) / 2
    have htv : t < v := by dsimp [v]; linarith [ht.2]
    have hvb : v < b := by dsimp [v]; linarith [ht.2]
    have hsub : Icc t v ⊆ Ico a b :=
      fun r hr => ⟨ht.1.trans hr.1, hr.2.trans_lt hvb⟩
    let f : ℝ → ℝ := fun r => componentAffine P G.flow c t r
      (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC)
    have hd : HasDerivWithinAt f
        (-2 * Real.pi - componentHalfScalar P G.flow c t *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) (Icc t v) t := by
      simpa only [hself] using componentAffine_hasDerivWithinAt G.flow c
        (hrho.mono hsub) ⟨le_rfl, htv.le⟩ ⟨le_rfl, htv.le⟩
        (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC)
    have hevent := hd.limsup_slope_le (by linarith :
      -2 * Real.pi - componentHalfScalar P G.flow c t *
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC <
      -2 * Real.pi - componentHalfScalar P G.flow c t *
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC + epsilon)
    obtain ⟨delta, hdelta, hclose⟩ := Metric.mem_nhdsWithin_iff.mp hevent
    refine ⟨min delta (v - t), lt_min hdelta (sub_pos.mpr htv), ?_⟩
    intro h hh htb
    have hhd : h < delta := hh.2.trans_le (min_le_left _ _)
    have hhv : t + h ≤ v := by
      have h := hh.2.trans_le (min_le_right delta (v - t))
      linarith
    have hball : t + h ∈ Metric.ball t delta := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
      exact hhd
    have hwindow : t + h ∈ Icc t v \ {t} := by
      refine ⟨⟨by linarith [hh.1], hhv⟩, ?_⟩
      simp only [mem_singleton_iff]
      linarith [hh.1]
    have hslope : (f (t + h) - f t) / h <
        -2 * Real.pi - componentHalfScalar P G.flow c t *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC + epsilon := by
      have hc := hclose ⟨hball, hwindow⟩
      change slope f t (t + h) < _ at hc
      simpa only [slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul,
        div_eq_mul_inv, mul_comm] using hc
    have hup := (hcmp t ht (t + h) ⟨by linarith [hh.1], htb⟩).2.1
    have heq : f t = DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC := hself _ _
    calc
      (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric (t + h)) c hSC -
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) / h ≤
          (f (t + h) - f t) / h := by
        rw [heq]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hup _) hh.1.le
      _ ≤ _ := hslope.le
  · intro t ht v hv
    have hsub : Icc t v ⊆ Ico a b :=
      fun r hr => ⟨ht.1.trans hr.1, hr.2.trans_lt hv.2⟩
    have hfactor := componentFactor_continuousOn G.flow c
      (hrho.mono hsub) ⟨le_rfl, hv.1.le⟩
    have hpositive : 0 < ∫ r in t..v, componentFactor P G.flow c t r :=
      intervalIntegral.integral_pos hv.1 hfactor
        (fun _ _ => (Real.exp_pos _).le)
        ⟨t, ⟨le_rfl, hv.1.le⟩, Real.exp_pos _⟩
    obtain ⟨hW, _, hbound⟩ := hcmp t ht v ⟨hv.1.le, hv.2⟩
    have hprod : 0 ≤ componentFactor P G.flow c t v *
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric v) c hSC :=
      mul_nonneg (Real.exp_pos _).le hW
    exact ⟨mul_pos (mul_pos (by norm_num) Real.pi_pos) hpositive, by linarith⟩

private def closedSlabIncoming (G : P.ClosedSlab a b) : P.IncomingSlab a b where
  lt := G.lt
  flow := G.flow
  equation := isSolutionOn_timeRestrict G.equation
    (fun _ ht => ⟨ht.1, ht.2.le⟩) (fun _ ht => ht)
  smoothUpTo := by
    intro p t ht
    obtain ⟨U, hU, hp, hsub, V, hV, htV, A, hA, heq⟩ :=
      G.smoothUpTo p t ⟨ht.1, ht.2.le⟩
    refine ⟨U, hU, hp, hsub, V, hV, htV, A, hA, ?_⟩
    intro s hs x hx i j
    exact heq s ⟨hs.1, ⟨hs.2.1, hs.2.2.le⟩⟩ x hx i j

theorem closed_component_smooth_width (G : P.ClosedSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ContinuousOn (fun t => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) (Icc a b) ∧
      (∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
        ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ b →
          (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric (t + h)) c hSC -
            DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) / h ≤
            -2 * Real.pi - componentHalfScalar P G.flow c t *
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC + epsilon) ∧
      ∀ t ∈ Icc a b, ∀ v ∈ Ioc t b,
        0 < 2 * Real.pi * (∫ r in t..v, componentFactor P G.flow c t r) ∧
        2 * Real.pi * (∫ r in t..v, componentFactor P G.flow c t r) ≤
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC := by
  let GI := closedSlabIncoming G
  have hincoming := incoming_component_smooth_width GI c hSC
  have hintegrated := incoming_component_integrated_width GI c hSC
  have hrho : ContinuousOn (componentHalfScalar P G.flow c) (Icc a b) :=
    componentHalfScalar_continuousOn G.flow G.equation c
  have hw : ContinuousOn
      (fun t => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) (Icc a b) :=
    DifferentialGeometry.Geometry.MinimalSurface.Width.continuousOn_componentWidth_metricFamily P
      (Analysis.TimeInterval.RealTimeInterval.closed a b G.lt.le) G.flow.metric G.equation.smoothMetric c hSC
  refine ⟨hw, ?_, ?_⟩
  · intro t ht epsilon hepsilon
    obtain ⟨delta, hdelta, hbound⟩ := hincoming.2.1 t ht epsilon hepsilon
    refine ⟨min delta (b - t), lt_min hdelta (sub_pos.mpr ht.2), ?_⟩
    intro h hh _htb
    have hsmall : h < b - t := hh.2.trans_le (min_le_right _ _)
    exact hbound h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ (by linarith)
  · intro t ht v hv
    have hsub : Icc t v ⊆ Icc a b :=
      fun r hr => ⟨ht.1.trans hr.1, hr.2.trans hv.2⟩
    have hbound : componentFactor P G.flow c t v *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric v) c hSC ≤
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC -
          2 * Real.pi * ∫ r in t..v, componentFactor P G.flow c t r := by
      apply Analysis.exp_integral_mul_le_of_forall_subinterval hv.1 (hrho.mono hsub) (hw.mono hsub)
      intro s hs r hr
      exact (hintegrated s ⟨ht.1.trans hs.1.le, hs.2.trans_le hv.2⟩
        r ⟨hr.1.le, hr.2.trans_le hv.2⟩).2.2
    have hfactor := componentFactor_continuousOn G.flow c
      (hrho.mono hsub) ⟨le_rfl, hv.1.le⟩
    have hpositive : 0 < ∫ r in t..v, componentFactor P G.flow c t r :=
      intervalIntegral.integral_pos hv.1 hfactor
        (fun _ _ => (Real.exp_pos _).le)
        ⟨t, ⟨le_rfl, hv.1.le⟩, Real.exp_pos _⟩
    have hprod : 0 ≤ componentFactor P G.flow c t v *
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric v) c hSC :=
      mul_nonneg (Real.exp_pos _).le
        (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth_nonneg P (G.flow.metric v) c hSC)
    exact ⟨mul_pos (mul_pos (by norm_num) Real.pi_pos) hpositive, by linarith⟩

end DifferentialGeometry.RicciFlow.Extinction.Families

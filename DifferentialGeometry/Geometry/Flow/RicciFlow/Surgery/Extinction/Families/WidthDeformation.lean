module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.Width
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.WidthDeformation
public import DifferentialGeometry.Geometry.Measure.Area.EssentialFamily

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

open DifferentialGeometry.Topology.ThreeManifold.EventData Extinction.CurveShortening

universe u

variable {P : OrientedThreeStage.{u}} {a b : ℝ}

theorem incoming_component_integrated_width_of_rampFamilyDeformation (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier)
    (hdata : Extinction.Families.ComponentInteriorRampDeformation P a b G.lt c) :
    ∀ s ∈ Ico a b, ∀ t ∈ Ico s b,
      0 ≤ DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ∧
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ≤
        Extinction.Families.componentAffine P G.flow c s t
          (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric s) c hSC) ∧
      Extinction.Families.componentFactor P G.flow c s t *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ≤
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, Extinction.Families.componentFactor P G.flow c s r := by
  let := P.component_connected c
  let := hSC
  obtain ⟨F, _hF, hmetric, hscalar, hbackground⟩ := Extinction.Families.incoming_component_solution G c
  have hrho (r : ℝ) (hr : r ∈ Ico a b) :
      Extinction.Families.halfScalarMinimum F r = Extinction.Families.componentHalfScalar P G.flow c r := by
    change sInf (range (F.scalar r)) / 2 =
      sInf (range (fun x : (P.component c).Carrier => G.flow.scalar r x.1)) / 2
    rw [show F.scalar r =
      (fun x : (P.component c).Carrier => G.flow.scalar r x.1) from
        funext (hscalar r hr)]
  have hwidth (r : ℝ) (hr : r ∈ Ico a b) :
      DifferentialGeometry.Geometry.MinimalSurface.Width.classWidth (F.metric r)
          (Topology.positiveFreeContractibleClass (P.component c).orientation) =
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric r) c hSC := by
    rw [hmetric r hr]
    rfl
  have hfactor {s t : ℝ} (hs : s ∈ Ico a b) (ht : t ∈ Ico s b) :
      DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor F s t = Extinction.Families.componentFactor P G.flow c s t := by
    have hexp : DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor F s t =
        Real.exp (∫ r in s..t, Extinction.Families.halfScalarMinimum F r) := by
      unfold DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor Extinction.Families.halfScalarMinimum
      rw [intervalIntegral.integral_div]
      congr 1
      ring
    rw [hexp]
    unfold Extinction.Families.componentFactor
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    exact hrho r ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hinterior {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo s b) :
      Extinction.Families.componentFactor P G.flow c s t *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ≤
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, Extinction.Families.componentFactor P G.flow c s r := by
    obtain ⟨B, hB⟩ := hbackground s hs t ht
    have hess : DifferentialGeometry.Geometry.Measure.Area.IsEssentialFamilyClass
        (Topology.positiveFreeContractibleClass (P.component c).orientation) :=
      DifferentialGeometry.Geometry.Measure.Area.isEssentialFamilyClass_of_pi2_zero
        (fun q => (Topology.ThreeManifold.rfs_homotopy_groups q).1)
        (Topology.positiveFreeContractibleClass (P.component c).orientation)
        (fun q => Topology.positiveFreeContractibleClass_nontrivial (P.component c).orientation q)
    have h := (Extinction.Families.rfs_integrated_class_width_of_rampFamilyDeformation B
      (fun p q hpq hp hq => hdata s hs t ht B p q hpq hp hq)
      (Topology.positiveFreeContractibleClass (P.component c).orientation) hess
      s ⟨le_rfl, ht.1.le⟩ t ⟨ht.1.le, le_rfl⟩).2.2
    rw [hB] at h
    have hs' : s ∈ Ico a b := ⟨hs.1.le, hs.2⟩
    have ht' : t ∈ Ico a b := ⟨hs.1.le.trans ht.1.le, ht.2⟩
    rw [hwidth s hs', hwidth t ht', hfactor hs' ⟨ht.1.le, ht.2⟩] at h
    have hJ : (∫ r in s..t, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor F s r) =
        ∫ r in s..t, Extinction.Families.componentFactor P G.flow c s r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht.1.le] at hr
      exact hfactor hs' ⟨hr.1, hr.2.trans_lt ht.2⟩
    rwa [hJ] at h
  obtain ⟨hrho_cont, hwidth_cont⟩ := Extinction.Families.incoming_component_continuity G c hSC
  intro s hs t ht
  have hnonneg := DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth_nonneg P (G.flow.metric t) c hSC
  have hbound : Extinction.Families.componentFactor P G.flow c s t *
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC ≤
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric s) c hSC -
          2 * Real.pi * ∫ r in s..t, Extinction.Families.componentFactor P G.flow c s r := by
    rcases eq_or_lt_of_le ht.1 with rfl | hst
    · simp only [Extinction.Families.componentFactor, intervalIntegral.integral_same, Real.exp_zero,
        one_mul, mul_zero, sub_zero, le_refl]
    · apply Analysis.exp_integral_mul_le_of_forall_subinterval hst
        (hrho_cont.mono (fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩))
        (hwidth_cont.mono (fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩))
      intro u hu v hv
      exact hinterior ⟨hs.1.trans_lt hu.1, hu.2.trans ht.2⟩
        ⟨hv.1, hv.2.trans ht.2⟩
  refine ⟨hnonneg, ?_, hbound⟩
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hbound

theorem incoming_component_incrementBound_of_rampFamilyDeformation (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier)
    (hdata : Extinction.Families.ComponentInteriorRampDeformation P a b G.lt c) :
    ∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
      ∀ h ∈ Ioo (0 : ℝ) delta, t + h < b →
        (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric (t + h)) c hSC -
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) / h ≤
          -2 * Real.pi - Extinction.Families.componentHalfScalar P G.flow c t *
            DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC + epsilon := by
  obtain ⟨hrho, _hw⟩ := Extinction.Families.incoming_component_continuity G c hSC
  have hcmp := incoming_component_integrated_width_of_rampFamilyDeformation G c hSC hdata
  have hself (s z : ℝ) : Extinction.Families.componentAffine P G.flow c s s z = z := by
    simp only [Extinction.Families.componentAffine, Extinction.Families.componentFactor, intervalIntegral.integral_same,
      Real.exp_zero, inv_one, one_mul, mul_zero, sub_zero]
  intro t ht epsilon hepsilon
  let v := (t + b) / 2
  have htv : t < v := by dsimp [v]; linarith [ht.2]
  have hvb : v < b := by dsimp [v]; linarith [ht.2]
  have hsub : Icc t v ⊆ Ico a b :=
    fun r hr => ⟨ht.1.trans hr.1, hr.2.trans_lt hvb⟩
  let f : ℝ → ℝ := fun r => Extinction.Families.componentAffine P G.flow c t r
    (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC)
  have hd : HasDerivWithinAt f
      (-2 * Real.pi - Extinction.Families.componentHalfScalar P G.flow c t *
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) (Icc t v) t := by
    simpa only [hself] using Extinction.Families.componentAffine_hasDerivWithinAt G.flow c
      (hrho.mono hsub) ⟨le_rfl, htv.le⟩ ⟨le_rfl, htv.le⟩
      (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC)
  have hevent := hd.limsup_slope_le (by linarith :
    -2 * Real.pi - Extinction.Families.componentHalfScalar P G.flow c t *
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC <
    -2 * Real.pi - Extinction.Families.componentHalfScalar P G.flow c t *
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
      -2 * Real.pi - Extinction.Families.componentHalfScalar P G.flow c t *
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

theorem closed_component_incrementBound_of_rampFamilyDeformation (G : P.ClosedSlab a b)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier)
    (hdata : Extinction.Families.ComponentInteriorRampDeformation P a b G.lt c) :
    ∀ t ∈ Ico a b, ∀ epsilon > 0, ∃ delta > 0,
      ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ b →
        (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric (t + h)) c hSC -
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) / h ≤
          -2 * Real.pi - Extinction.Families.componentHalfScalar P G.flow c t *
            DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC + epsilon := by
  have hincoming :=
    incoming_component_incrementBound_of_rampFamilyDeformation (closedSlabIncoming G) c hSC hdata
  intro t ht epsilon hepsilon
  obtain ⟨delta, hdelta, hbound⟩ := hincoming t ht epsilon hepsilon
  refine ⟨min delta (b - t), lt_min hdelta (sub_pos.mpr ht.2), ?_⟩
  intro h hh _htb
  have hsmall : h < b - t := hh.2.trans_le (min_le_right _ _)
  exact hbound h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ (by linarith)

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

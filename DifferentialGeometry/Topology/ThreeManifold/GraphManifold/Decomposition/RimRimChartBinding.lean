module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskOrientedIsotopy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimFlowEdgeHandle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceTop
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.CurveCoordinates
public import DifferentialGeometry.Topology.Compactness.TubeLemma
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimCornerScale
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalLinearization
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ImmersionOpen
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRimChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRimParam
public import Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Adapted
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners
public import DifferentialGeometry.Topology.Manifold.ChartRadius

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section Param

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]

theorem rimParamReparam_props {P B : Y → ℝ} (hP : ContMDiff I 𝓘(ℝ, ℝ) ∞ P)
    {U : TopologicalSpace.Opens Y} (Fl : ℝ → U ≃ₘ⟮I, I⟯ U)
    (hFl : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × U => Fl q.1 q.2)) {a₀ b₀ r' : ℝ}
    (hFlP : ∀ z : U, P z = 0 → -r' ≤ B z → ∀ t ∈ Ioo a₀ b₀, P (Fl t z) = t)
    (hFlB : ∀ (z : U) (t : ℝ), |B z| < r' → B (Fl t z) = B z)
    (C : EuclideanSpace ℝ (Fin 2) → Y) {δ : ℝ} (hδ1 : δ < 1) (hδr : δ ≤ r')
    (hC : ContMDiffOn (𝓡 2) I ∞ C {z | |‖z‖ - 1| < δ}) (hCinj : InjOn C {z | |‖z‖ - 1| < δ})
    (hCimm : ∀ z, |‖z‖ - 1| < δ → Injective (mfderiv (𝓡 2) I C z))
    (hCP : ∀ z, |‖z‖ - 1| < δ → P (C z) = 0 ∧ B (C z) = 1 - ‖z‖)
    (hCU : ∀ z, |‖z‖ - 1| < δ → C z ∈ U) {lam : ℝ} (hlam : 0 < lam) (hlamδ : 3 * lam < δ)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτd : ∀ y ∈ Icc (-3 : ℝ) 3, 0 < deriv τ y) (b : Bool)
    (hτw : ∀ y ∈ Icc (-3 : ℝ) 3, endCoord b (τ y) ∈ Ioo a₀ b₀) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) I ∞
        (rimParam Fl C 1 ∘ rimReparam lam τ b) {p | p.2 ∈ rimBox 3} ∧
      InjOn (rimParam Fl C 1 ∘ rimReparam lam τ b) {p | p.2 ∈ rimBox 3} ∧
      (∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 → Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) I
        (rimParam Fl C 1 ∘ rimReparam lam τ b) p)) ∧
      ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 →
        P ((rimParam Fl C 1 ∘ rimReparam lam τ b) p) = endCoord b (τ p.2.2) ∧
          B ((rimParam Fl C 1 ∘ rimReparam lam τ b) p) = -(lam * p.2.1) := by
  have hCP' : ∀ z, |‖z‖ - 1| < δ → P (C z) = 0 ∧ B (C z) = 1 * (1 - ‖z‖) := fun z hz =>
    ⟨(hCP z hz).1, by rw [one_mul]; exact (hCP z hz).2⟩
  obtain ⟨hsm, hinj, himm, hval⟩ :=
    rimParam_props hP Fl hFl hFlP hFlB C one_pos hδ1 (by rw [one_mul]; exact hδr) hC hCinj
      hCimm hCP' hCU
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmaps : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 →
      |(rimReparam lam τ b p).2.1| < 1 * δ ∧ (rimReparam lam τ b p).2.2 ∈ Ioo a₀ b₀ := by
    intro p hp
    refine ⟨?_, hτw _ ⟨(abs_lt.mp hp.2).1.le, (abs_lt.mp hp.2).2.le⟩⟩
    change |lam * p.2.1| < 1 * δ
    rw [abs_mul, abs_of_pos hlam, one_mul]
    nlinarith [hp.1, abs_nonneg p.2.1]
  have hΩ : IsOpen {p : Circle × (ℝ × ℝ) | |p.2.1| < 1 * δ ∧ p.2.2 ∈ Ioo a₀ b₀} :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
  have hR := contMDiff_rimReparam lam hτ b
  refine ⟨hsm.comp hR.contMDiffOn fun p hp => hmaps p hp, hinj.comp
    (rimReparam_injOn hlam.ne' hτ hτd b) fun p hp => hmaps p hp, fun p hp => ?_,
    fun p hp => ?_⟩
  · have hFd : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) I (rimParam Fl C 1)
        (rimReparam lam τ b p) :=
      ((hsm _ (hmaps p hp)).contMDiffAt (hΩ.mem_nhds (hmaps p hp))).mdifferentiableAt hn
    have hRd := (hR p).mdifferentiableAt hn
    rw [mfderiv_comp p hFd hRd]
    exact (himm _ (hmaps p hp).1 (hmaps p hp).2).comp (rimReparam_mfderiv_injective
      hlam.ne' hτ b p (hτd _ ⟨(abs_lt.mp hp.2).1.le, (abs_lt.mp hp.2).2.le⟩).ne')
  · obtain ⟨h1, h2⟩ := hval _ (hmaps p hp).1 (hmaps p hp).2
    exact ⟨h1, h2⟩

end Param

section Chart

variable {Y M HM : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Y] [TopologicalSpace HM]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM} [TopologicalSpace M] [ChartedSpace HM M]

theorem exists_rimChart_of_param (ι : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J Y M ∞)
    (hι : ι.source = univ) (G : Circle × (ℝ × ℝ) → Y)
    (hG : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G
      {p | p.2 ∈ rimBox 2})
    (hGinj : InjOn G {p | p.2 ∈ rimBox 2})
    (hGimm : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 2 →
      Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G p)) :
    ∃ χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) J (Circle × (ℝ × ℝ)) M ∞,
      (∀ p, p ∈ χ.source ↔ p.2 ∈ rimBox 2) ∧ ∀ p, p.2 ∈ rimBox 2 → χ p = ι (G p) := by
  have hΩ : IsOpen {p : Circle × (ℝ × ℝ) | p.2 ∈ rimBox 2} :=
    (isOpen_rimBox 2).preimage continuous_snd
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × (ℝ × ℝ)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  obtain ⟨χY, hs, -, hχY⟩ := Manifold.exists_partialDiffeomorph_of_injOn_immersion G hΩ hG hGinj
    (fun p hp => hGimm p hp) hd
  refine ⟨χY.trans ι, fun p => ?_, fun p _ => ?_⟩
  · change p ∈ χY.source ∩ χY ⁻¹' ι.source ↔ _
    rw [hs, hι, preimage_univ, inter_univ]
    rfl
  · change ι (χY p) = ι (G p)
    rw [hχY]

end Chart

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem PreparedGraphManifoldRows.exists_cornerChartScale (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (e : Pr.rows.edge.EdgeEnd) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ lam, 0 < lam → lam ≤ l₀ →
      ∃ κ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) Pr.rows.circle.Base ∞,
        κ.source = rimBox 3 ∧
        (∀ v, κ v = (Pr.rows.labelledTubes.chart e).toPartialEquiv.symm (lam • v)) ∧
        (∀ v ∈ rimBox 3, Pr.rows.labelledTubes.chart e (κ v) = lam • v) ∧
        κ (0, 0) = Pr.rows.junctions.rimBase e.1 ∧
        κ.target ⊆ (safe.cornerBase e : Set _) ∩ (Pr.globalFaces.base : Set Pr.rows.circle.Base) ∧
        (∀ v : ℝ × ℝ, |v.1| ≤ 3 → |v.2| ≤ 3 →
          lam • v ∈ (Pr.rows.labelledTubes.chart e).target ∧
          (Pr.rows.labelledTubes.chart e).toPartialEquiv.symm (lam • v) ∈ safe.cornerBase e) ∧
        (∀ v ∈ rimBox 3,
          Pr.globalFaces.fn (Pr.globalFaces.actualFace.symm (.vertical e.component)) (κ v) =
            -(lam * v.1) ∧
          Pr.globalFaces.fn (Pr.globalFaces.actualFace.symm
            (.horizontal (Pr.rows.junctions.horizontal e))) (κ v) = -(lam * v.2)) ∧
        (∀ f v, f ≠ Pr.globalFaces.actualFace.symm (.vertical e.component) →
          f ≠ Pr.globalFaces.actualFace.symm (.horizontal (Pr.rows.junctions.horizontal e)) →
          v ∈ rimBox 3 → Pr.globalFaces.fn f (κ v) < 0) := by
  classical
  set GF := Pr.globalFaces with hGF
  set κ₀ := Pr.rows.labelledTubes.chart e with hκ₀
  set fv := GF.actualFace.symm (.vertical e.component) with hfv
  set fh := GF.actualFace.symm (.horizontal (Pr.rows.junctions.horizontal e)) with hfh
  have _ : Finite GF.Face := GF.finite
  obtain ⟨Vc, hVc0, hVcsub, hVc⟩ := GF.canonical_near_corner e
  have hsrc : Pr.rows.junctions.rimBase e.1 ∈ κ₀.source := by
    rw [hκ₀, Pr.rows.labelledTubes.chart_source e]
    exact Pr.rows.labelledTubes.rimBase_mem e
  have hc0 : κ₀ (Pr.rows.junctions.rimBase e.1) = 0 := Pr.rows.labelledTubes.chart_center e
  set A : GF.Face → Set Pr.rows.circle.Base := fun f =>
    {c | c ∈ GF.base ∧ (f ≠ fv → f ≠ fh → GF.fn f c < 0)} with hA
  have hAo : ∀ f, IsOpen (A f) := by
    intro f
    by_cases h : f ≠ fv ∧ f ≠ fh
    · have hset : A f = (GF.base : Set _) ∩ GF.fn f ⁻¹' Iio 0 := by
        ext c
        simp only [hA, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio]
        exact ⟨fun hc => ⟨hc.1, hc.2 h.1 h.2⟩, fun hc => ⟨hc.1, fun _ _ => hc.2⟩⟩
      rw [hset]
      exact (GF.smooth f).continuousOn.isOpen_inter_preimage GF.base.isOpen isOpen_Iio
    · have hset : A f = (GF.base : Set _) := by
        ext c
        simp only [hA, mem_ofPred_eq, SetLike.mem_coe]
        refine ⟨fun hc => hc.1, fun hc => ⟨hc, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩⟩
      rw [hset]
      exact GF.base.isOpen
  set O : Set Pr.rows.circle.Base :=
    (safe.cornerBase e : Set _) ∩ (Vc : Set _) ∩ ((GF.base : Set _) ∩ ⋂ f, A f) with hO
  have hOo : IsOpen O :=
    ((safe.cornerBase e).isOpen.inter Vc.isOpen).inter (GF.base.isOpen.inter (isOpen_iInter_of_finite hAo))
  have hcanon0 := hVc _ hVc0
  have hfv0 : GF.fn fv (Pr.rows.junctions.rimBase e.1) = 0 := by
    rw [hcanon0.1, ← hκ₀, hc0]
    simp
  have hfh0 : GF.fn fh (Pr.rows.junctions.rimBase e.1) = 0 := by
    rw [hcanon0.2, ← hκ₀, hc0]
    simp
  have hvh : fv ≠ fh := by
    intro h
    have := GF.actualFace.symm.injective h
    cases this
  have hbase0 : Pr.rows.junctions.rimBase e.1 ∈ GF.base := (hVcsub hVc0).1
  obtain ⟨-, -, -, hneg⟩ := GF.double_registered _ hbase0 fv fh hvh hfv0 hfh0
  have hcO : Pr.rows.junctions.rimBase e.1 ∈ O := by
    refine ⟨⟨safe.rimBase_mem e, hVc0⟩, hbase0, mem_iInter.mpr fun f => ⟨hbase0, fun h1 h2 => ?_⟩⟩
    exact hneg f h1 h2
  obtain ⟨l₀, hl₀, hscale⟩ := DifferentialGeometry.Topology.Manifold.exists_cornerScale
    κ₀ hsrc hc0 hOo hcO (by norm_num : (0 : ℝ) < 3)
  refine ⟨l₀, hl₀, fun lam hlam hll => ?_⟩
  have hbox : ∀ v ∈ rimBox 3, lam • v ∈ κ₀.target :=
    fun v hv => (hscale lam hlam hll v hv.1.le hv.2.le).1
  have hgood : ∀ v ∈ rimBox 3, κ₀.toPartialEquiv.symm (lam • v) ∈ O :=
    fun v hv => (hscale lam hlam hll v hv.1.le hv.2.le).2
  refine ⟨scaledChart κ₀ lam 3 hlam hbox, rfl, fun v => rfl,
    fun v hv => chart_scaledChart κ₀ lam 3 hlam hbox hv, ?_, ?_, fun v h1 h2 =>
      ⟨(hscale lam hlam hll v h1 h2).1, (hscale lam hlam hll v h1 h2).2.1.1⟩, fun v hv => ?_,
    fun f v h1 h2 hv => ?_⟩
  · change κ₀.toPartialEquiv.symm (lam • ((0 : ℝ), (0 : ℝ))) = _
    rw [show lam • ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) by simp, ← hc0]
    exact κ₀.toPartialEquiv.left_inv hsrc
  · intro c hc
    have hc' : c = κ₀.toPartialEquiv.symm (lam • (lam⁻¹ • κ₀ c)) := by
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      exact (κ₀.toPartialEquiv.left_inv hc.1).symm
    have hmem := hgood _ hc.2
    rw [← hc'] at hmem
    exact ⟨hmem.1.1, hmem.2.1⟩
  · have hmem := hgood v hv
    have hk := chart_scaledChart κ₀ lam 3 hlam hbox hv
    obtain ⟨h1, h2⟩ := hVc _ hmem.1.2
    change GF.fn fv (κ₀.toPartialEquiv.symm (lam • v)) = _ ∧
      GF.fn fh (κ₀.toPartialEquiv.symm (lam • v)) = _
    rw [h1, h2]
    change -(κ₀ (scaledChart κ₀ lam 3 hlam hbox v)).1 = _ ∧
      -(κ₀ (scaledChart κ₀ lam 3 hlam hbox v)).2 = _
    rw [hk]
    simp
  · have hmem := hgood v hv
    exact (mem_iInter.mp hmem.2.2 f).2 h1 h2

theorem Rows.proj_eq_chart_symm (Rw : Rows W E) (e : Rw.edge.EdgeEnd)
    {x : W.Carrier} (hx : x ∈ Rw.circle.tube (Rw.labelledTubes.base e))
    (hxs : x ∈ Rw.edge.source) {X Y : ℝ}
    (hX : Rw.edge.height ⟨x, hxs⟩ - Rw.edge.level = X)
    (hY : Rw.slim.residualFn (Rw.junctions.horizontal e) x = Y) :
    ∃ hxd : x ∈ Rw.circle.domain,
      Rw.circle.proj ⟨x, hxd⟩ ∈ Rw.labelledTubes.base e ∧
      Rw.labelledTubes.chart e (Rw.circle.proj ⟨x, hxd⟩) = (X, Y) ∧
      Rw.circle.proj ⟨x, hxd⟩ = (Rw.labelledTubes.chart e).toPartialEquiv.symm (X, Y) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y.2, hy, ?_, ?_⟩
  · obtain ⟨hxs', hh⟩ := Rw.labelledTubes.height_eq e y hy
    have hf := Rw.labelledTubes.face_eq e y hy
    refine Prod.ext ?_ ?_
    · rw [hh, ← hX]
    · rw [hf, ← hY]
  · have hch : Rw.labelledTubes.chart e (Rw.circle.proj y) = (X, Y) := by
      obtain ⟨hxs', hh⟩ := Rw.labelledTubes.height_eq e y hy
      have hf := Rw.labelledTubes.face_eq e y hy
      refine Prod.ext ?_ ?_
      · rw [hh, ← hX]
      · rw [hf, ← hY]
    have hsrc : Rw.circle.proj y ∈ (Rw.labelledTubes.chart e).source := by
      rw [Rw.labelledTubes.chart_source e]
      exact hy
    rw [← hch]
    exact ((Rw.labelledTubes.chart e).toPartialEquiv.left_inv hsrc).symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
end
end

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.GraphManifold.diskCharts
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold.diskSmooth

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem endCoord_zero (b : Bool) : endCoord b 0 = ((iccEnd b : Icc (0 : ℝ) 1) : ℝ) := by
  cases b <;> simp [endCoord, iccEnd]

theorem endCoord_sub_zero (b : Bool) (s : ℝ) : |endCoord b s - endCoord b 0| = |s| := by
  cases b <;> simp [endCoord, abs_neg]

theorem endCoord_affine (b : Bool) (s : ℝ) :
    endCoord b s = (if b then -1 else 1) * s + (if b then 1 else 0) := by
  cases b
  · simp [endCoord]
  · simp [endCoord]
    ring

theorem endCoord_mem_window (b : Bool) {ε s : ℝ} (hs : |s| < ε / 2) :
    endCoord b s ∈ Ioo (-(ε / 2)) (1 + ε / 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hs
  cases b <;> simp only [endCoord, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> linarith

theorem endCoord_mem_Icc (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    endCoord b s ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [endCoord, Bool.false_eq_true, ite_false, ite_true]
  · exact hs
  · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

private theorem rcb_interval_abs {x d a : ℝ}
    (hx : x ∈ Ioo (-d) d) (hda : d ≤ a) : |x| < a :=
  abs_lt.mpr ⟨(neg_le_neg hda).trans_lt hx.1, hx.2.trans_le hda⟩

private theorem rcb_scale_bounds {a d : ℝ} (ha : 0 < a) (had : a ≤ d / 4) :
    3 * a < d ∧ 2 * a < d := by
  constructor <;> linarith only [ha, had]

private theorem rcb_radial_lower {a x : ℝ} (ha : 0 < a) (hx : -2 ≤ x) :
    -(2 * a) ≤ a * x := by
  calc
    -(2 * a) = a * (-2) := by rw [mul_neg, mul_comm]
    _ ≤ a * x := mul_le_mul_of_nonneg_left hx ha.le

private theorem rcb_radial_pos {a d x : ℝ}
    (ha : 0 < a) (had : a ≤ d / 4) (hd : d < 1) (hx : -2 ≤ x) :
    0 < 1 + a * x := by
  calc
    0 < 1 - 2 * a := sub_pos.mpr ((rcb_scale_bounds ha had).2.trans hd)
    _ ≤ 1 + a * x := by
      simpa only [sub_eq_add_neg] using add_le_add (le_refl (1 : ℝ)) (rcb_radial_lower ha hx)

private theorem rcb_widen_Icc {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) : x ∈ Icc (-3 : ℝ) 3 :=
  ⟨(by norm_num : (-3 : ℝ) ≤ -2).trans hx.1,
    hx.2.trans (by norm_num : (2 : ℝ) ≤ 3)⟩

private theorem rcb_target_of_projection (Pr : PreparedGraphManifoldRows W E)
    (κ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) Pr.rows.circle.Base ∞)
    (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model
      (Circle × (ℝ × ℝ)) W.Carrier ∞)
    (hκs : κ.source = rimBox 3)
    (hχs : ∀ p, p ∈ χ.source ↔ p.2 ∈ rimBox 2)
    (hχproj : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 2 →
      ∃ hx : χ p ∈ Pr.rows.circle.domain, Pr.rows.circle.proj ⟨χ p, hx⟩ = κ p.2) :
    χ.target = Pr.rows.circle.tube (κ '' rimBox 2) := by
  classical
  have h23 : ∀ v : ℝ × ℝ, v ∈ rimBox 2 → v ∈ rimBox 3 := fun v hv =>
    ⟨hv.1.trans (by norm_num), hv.2.trans (by norm_num)⟩
  apply Subset.antisymm
  · intro x hx
    have hsrc : χ.symm x ∈ χ.source := χ.toPartialEquiv.map_target hx
    have hxeq : χ (χ.symm x) = x := χ.toPartialEquiv.right_inv hx
    have hv2 := (hχs _).mp hsrc
    obtain ⟨hxd, hpr⟩ := hχproj _ hv2
    refine ⟨⟨χ (χ.symm x), hxd⟩, ?_, hxeq⟩
    rw [mem_preimage, hpr]
    exact mem_image_of_mem κ hv2
  · rintro _ ⟨y, ⟨v, hv, hyv⟩, rfl⟩
    have hsrcv : ∀ θ : Circle, (θ, v) ∈ χ.source := fun θ => (hχs _).mpr hv
    have hcont : Continuous (fun θ : Circle => χ (θ, v)) :=
      χ.contMDiffOn.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) hsrcv
    have hfib : range (fun θ : Circle => χ (θ, v)) ⊆ Pr.rows.circle.fibre (κ v) := by
      rintro _ ⟨θ, rfl⟩
      obtain ⟨hxd, hpr⟩ := hχproj (θ, v) hv
      exact ⟨⟨_, hxd⟩, by rw [mem_preimage, hpr]; rfl, rfl⟩
    have hTf : Pr.rows.circle.fibre (κ v) ∩ χ.target ⊆ range (fun θ : Circle => χ (θ, v)) := by
      rintro x ⟨⟨x', hx', hx'e⟩, hxT⟩
      have hsrc : χ.symm x ∈ χ.source := χ.toPartialEquiv.map_target hxT
      have hxeq : χ (χ.symm x) = x := χ.toPartialEquiv.right_inv hxT
      have hv2 := (hχs _).mp hsrc
      obtain ⟨hxd, hpr⟩ := hχproj _ hv2
      have hpx : Pr.rows.circle.proj ⟨χ (χ.symm x), hxd⟩ = κ v := by
        have h1 : (⟨χ (χ.symm x), hxd⟩ : Pr.rows.circle.domain) = x' :=
          Subtype.ext (hxeq.trans hx'e.symm)
        rw [h1]
        exact hx'
      have hvv : (χ.symm x).2 = v := by
        refine κ.toPartialEquiv.injOn ?_ ?_ (hpr.symm.trans hpx)
        · rw [hκs]
          exact h23 _ hv2
        · rw [hκs]
          exact h23 _ hv
      refine ⟨(χ.symm x).1, ?_⟩
      change χ ((χ.symm x).1, v) = x
      rw [← hvv]
      exact hxeq
    have hrange := Pr.rows.circle.range_eq_fibre (fun θ : Circle => χ (θ, v)) hcont hfib
      χ.open_target (by rintro _ ⟨θ, rfl⟩; exact χ.toPartialEquiv.map_source (hsrcv θ)) hTf
    have hmem : (y : W.Carrier) ∈ Pr.rows.circle.fibre (κ v) := ⟨y, by
      rw [mem_preimage, mem_singleton_iff]; exact hyv.symm, rfl⟩
    rw [← hrange] at hmem
    obtain ⟨θ, hθ⟩ := hmem
    rw [← hθ]
    exact χ.toPartialEquiv.map_source (hsrcv θ)

section PerEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Y]

theorem PreparedGraphManifoldRows.exists_endRimChart (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (i : Fin Pr.rows.edgeModels.intervalCount)
    (b : Bool) {V : Set Pr.rows.edge.Base} (hV : IsOpen V) {φ : Pr.rows.edge.Base → ℝ}
    (hφ : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ V) (hφinj : InjOn φ V)
    (hφβ : ∀ t, φ (Pr.rows.edgeModels.intervalBase i t) = t)
    (hrange : range (Pr.rows.edgeModels.intervalBase i) ⊆ V) {ε : ℝ} (hε : 0 < ε)
    (j : Y → Pr.rows.edge.source) (hj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) W.model ∞ j)
    (hjV : ∀ y, Pr.rows.edge.proj (j y) ∈ V)
    (ι : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) W.model Y W.Carrier ∞)
    (hιs : ι.source = univ) (hιj : ∀ y, ι y = (j y : W.Carrier))
    (H : EdgeHandle W) (Hm : ClosedCell 2 × Icc (0 : ℝ) 1 → Y)
    (hHm : ∀ p, H.map p = (j (Hm p) : W.Carrier))
    (hrim : (fun w => H.map (w, iccEnd b)) '' diskRim =
      Pr.rows.edge.rim (Pr.rows.edgeModels.intervalBase i (iccEnd b)))
    {δ r' : ℝ} {U : TopologicalSpace.Opens Y}
    (Fl : ℝ → U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ U)
    (C : EuclideanSpace ℝ (Fin 2) → Y) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδr : δ ≤ r')
    (hFl : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ∞ (fun q : ℝ × U => Fl q.1 q.2))
    (hFlP : ∀ z : U, φ (Pr.rows.edge.proj (j z)) = 0 →
      -r' ≤ Pr.rows.edge.level - Pr.rows.edge.height (j z) →
      ∀ t ∈ Ioo (-(ε / 2)) (1 + ε / 2), φ (Pr.rows.edge.proj (j (Fl t z))) = t)
    (hFlB : ∀ (z : U) (t : ℝ), |Pr.rows.edge.level - Pr.rows.edge.height (j z)| < r' →
      Pr.rows.edge.level - Pr.rows.edge.height (j (Fl t z)) =
        Pr.rows.edge.level - Pr.rows.edge.height (j z))
    (hC : ContMDiffOn (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ C {z | |‖z‖ - 1| < δ})
    (hCinj : InjOn C {z | |‖z‖ - 1| < δ})
    (hCimm : ∀ z, |‖z‖ - 1| < δ →
      Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) C z))
    (hCP : ∀ z, |‖z‖ - 1| < δ → φ (Pr.rows.edge.proj (j (C z))) = 0 ∧
      Pr.rows.edge.level - Pr.rows.edge.height (j (C z)) = 1 - ‖z‖)
    (hCU : ∀ z, |‖z‖ - 1| < δ → C z ∈ U)
    (hHmC : ∀ (w : ClosedCell 2) (t : Icc (0 : ℝ) 1), 1 - δ < ‖(w : EuclideanSpace ℝ (Fin 2))‖ →
      ∃ hw : C w ∈ U, Hm (w, t) = ((Fl (t : ℝ) ⟨C w, hw⟩ : U) : Y)) :
    ∃ (lam : ℝ) (κ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) Pr.rows.circle.Base ∞)
      (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞),
      0 < lam ∧
      κ.source = rimBox 3 ∧
      (∀ v ∈ rimBox 3, Pr.rows.labelledTubes.chart (Pr.rows.edgeModels.endpointEquiv (i, b))
        (κ v) = lam • v) ∧
      κ (0, 0) = Pr.rows.junctions.rimBase (Pr.rows.edgeModels.endpointEquiv (i, b)).1 ∧
      κ.target ⊆ (safe.cornerBase (Pr.rows.edgeModels.endpointEquiv (i, b)) : Set _) ∩
        (Pr.globalFaces.base : Set Pr.rows.circle.Base) ∧
      (∀ v ∈ rimBox 3,
        Pr.globalFaces.fn (Pr.globalFaces.actualFace.symm
            (.vertical (Pr.rows.edgeModels.endpointEquiv (i, b)).component)) (κ v) =
          -(lam * v.1) ∧
        Pr.globalFaces.fn (Pr.globalFaces.actualFace.symm (.horizontal
            (Pr.rows.junctions.horizontal (Pr.rows.edgeModels.endpointEquiv (i, b))))) (κ v) =
          -(lam * v.2)) ∧
      (∀ f v, f ≠ Pr.globalFaces.actualFace.symm
            (.vertical (Pr.rows.edgeModels.endpointEquiv (i, b)).component) →
        f ≠ Pr.globalFaces.actualFace.symm (.horizontal
            (Pr.rows.junctions.horizontal (Pr.rows.edgeModels.endpointEquiv (i, b)))) →
        v ∈ rimBox 3 → Pr.globalFaces.fn f (κ v) < 0) ∧
      (∀ p, p ∈ χ.source ↔ p.2 ∈ rimBox 2) ∧
      (∀ p ∈ χ.source, ∃ hx : χ p ∈ Pr.rows.circle.domain,
        Pr.rows.circle.proj ⟨χ p, hx⟩ = κ p.2) ∧
      χ.target = Pr.rows.circle.tube (κ '' rimBox 2) ∧
      χ '' {p | p.2 = (0, 0)} = (fun x : ClosedCell 2 => H.map (x, iccEnd b)) '' diskRim ∧
      RimProductAt χ H b ∧
      closure χ.target ⊆ safe.corner (Pr.rows.edgeModels.endpointEquiv (i, b)) ∧
      (∀ p ∈ χ.source, ∃ hx : χ p ∈ Pr.rows.edge.source,
        Pr.rows.edge.height ⟨χ p, hx⟩ - Pr.rows.edge.level = lam * p.2.1) ∧
      (∀ p ∈ χ.source, Pr.rows.slim.residualFn
        (Pr.rows.junctions.horizontal (Pr.rows.edgeModels.endpointEquiv (i, b))) (χ p) =
          lam * p.2.2) ∧
      χ.target ⊆ Pr.rows.labelledTubes.tube (Pr.rows.edgeModels.endpointEquiv (i, b)) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := Pr.rows.edgeModels.endpointEquiv (i, b) with he
  have he1 : e.1 = Pr.rows.edgeModels.intervalBase i (iccEnd b) :=
    Pr.rows.edgeModels.endpointEquiv_apply i b
  have hecb : e.1 ∈ Pr.rows.edge.cbase := Pr.rows.edge.frontier_cbase_subset e.2
  have hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun y : Y => φ (Pr.rows.edge.proj (j y))) := fun y =>
    (hφ.contMDiffAt (hV.mem_nhds (hjV y))).comp y ((Pr.rows.edge.proj_smooth.comp hj) y)
  have hCP1 : ∀ z, |‖z‖ - 1| < δ → φ (Pr.rows.edge.proj (j (C z))) = 0 ∧
      Pr.rows.edge.level - Pr.rows.edge.height (j (C z)) = 1 * (1 - ‖z‖) := fun z hz =>
    ⟨(hCP z hz).1, by rw [one_mul]; exact (hCP z hz).2⟩
  obtain ⟨hFsm, -, -, hFval⟩ :=
    rimParam_props (P := fun y : Y => φ (Pr.rows.edge.proj (j y)))
      (B := fun y : Y => Pr.rows.edge.level - Pr.rows.edge.height (j y)) hg Fl hFl hFlP hFlB C
      one_pos hδ1 (by rw [one_mul]; exact hδr) hC hCinj hCimm hCP1 hCU
  set F := rimParam Fl C 1 with hFdef
  set ΩF : Set (Circle × (ℝ × ℝ)) :=
    {p | |p.2.1| < 1 * δ ∧ p.2.2 ∈ Ioo (-(ε / 2)) (1 + ε / 2)} with hΩFdef
  have hΩF : IsOpen ΩF :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
  have hwin0 : ∀ s : ℝ, |s| < ε / 2 → endCoord b s ∈ Ioo (-(ε / 2)) (1 + ε / 2) :=
    fun s hs => endCoord_mem_window b hs
  have hcentral : ∀ θ : Circle, F (θ, (0, endCoord b 0)) = Hm (circleRimPoint θ, iccEnd b) := by
    intro θ
    have hw : 1 - δ < ‖((circleRimPoint θ : ClosedCell 2) : EuclideanSpace ℝ (Fin 2))‖ := by
      rw [mem_diskRim_iff.mp (circleRimPoint_mem_diskRim θ)]
      exact sub_lt_self 1 hδ0
    obtain ⟨hCw, hHmw⟩ := hHmC (circleRimPoint θ) (iccEnd b) hw
    rw [hHmw, hFdef]
    have hpol : rimPolar 1 (θ, 0) =
        ((circleRimPoint θ : ClosedCell 2) : EuclideanSpace ℝ (Fin 2)) := by
      rw [circleRimPoint_val]
      simp [rimPolar, planeOfCircle]
    unfold rimParam
    simp only
    rw [hpol, flowExt_of_mem Fl hCw, endCoord_zero]
  have hcentralRim : ∀ θ : Circle,
      (j (F (θ, (0, endCoord b 0))) : W.Carrier) ∈ Pr.rows.edge.rim e.1 := by
    intro θ
    rw [hcentral, ← hHm, he1, ← hrim]
    exact ⟨circleRimPoint θ, circleRimPoint_mem_diskRim θ, rfl⟩
  have hrimFib : Pr.rows.edge.rim e.1 = Pr.rows.circle.fibre (Pr.rows.junctions.rimBase e.1) :=
    Pr.rows.junctions.rim_fibre e.1 hecb
  have hfibTube : Pr.rows.circle.fibre (Pr.rows.junctions.rimBase e.1) ⊆
      Pr.rows.circle.tube (Pr.rows.labelledTubes.base e) :=
    Pr.rows.circle.fibre_subset_tube (Pr.rows.labelledTubes.rimBase_mem e)
  have hcentralProj : ∀ θ : Circle, Pr.rows.edge.proj (j (F (θ, (0, endCoord b 0)))) = e.1 := by
    intro θ
    obtain ⟨x', ⟨hx'1, -⟩, hx'e⟩ := hcentralRim θ
    have : x' = j (F (θ, (0, endCoord b 0))) := Subtype.ext hx'e
    rw [← this]
    exact hx'1
  have hFcont : ContinuousOn (fun q => (j (F q) : W.Carrier)) ΩF :=
    (continuous_subtype_val.comp hj.continuous).comp_continuousOn hFsm.continuousOn
  have hTo : IsOpen (Pr.rows.circle.tube (Pr.rows.labelledTubes.base e)) :=
    Pr.rows.circle.isOpen_tube (Pr.rows.labelledTubes.base e).isOpen
  have hz₀ : ∀ θ : Circle, (θ, ((0 : ℝ), endCoord b 0)) ∈ ΩF ∧
      (fun q => (j (F q) : W.Carrier)) (θ, ((0 : ℝ), endCoord b 0)) ∈
        Pr.rows.circle.tube (Pr.rows.labelledTubes.base e) := by
    intro θ
    refine ⟨⟨by rw [abs_zero, one_mul]; exact hδ0, hwin0 0 (by rw [abs_zero]; exact div_pos hε (by norm_num))⟩, ?_⟩
    exact hfibTube (hrimFib ▸ hcentralRim θ)
  obtain ⟨η, hη, hbox⟩ := DifferentialGeometry.Topology.exists_box_subset_of_continuousOn (F := fun q => (j (F q) : W.Carrier)) hΩF hFcont hTo
    ((0 : ℝ), endCoord b 0) hz₀
  have hdesc : ∀ y : Y, (j y : W.Carrier) ∈ Pr.rows.circle.tube (Pr.rows.labelledTubes.base e) →
      Pr.rows.slim.residualFn (Pr.rows.junctions.horizontal e) (j y) =
        Pr.rows.labelledTubes.descended e (Pr.rows.edge.proj (j y)) := by
    intro y hy
    obtain ⟨y', hy', hy'e⟩ := hy
    obtain ⟨hx, hxe⟩ := Pr.rows.labelledTubes.descended_eq e y' hy'
    have h1 : (⟨(y' : W.Carrier), hx⟩ : Pr.rows.edge.source) = j y := Subtype.ext hy'e
    rw [← hy'e, hxe, h1]
  set δ₀ : ℝ := min η (ε / 2) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min hη (div_pos hε (by norm_num))
  have hδ₀η : δ₀ ≤ η := min_le_left _ _
  have hδ₀ε : δ₀ ≤ ε / 2 := min_le_right _ _
  set γ : ℝ → Pr.rows.edge.Base :=
    fun s => Pr.rows.edge.proj (j (F ((1 : Circle), ((0 : ℝ), endCoord b s)))) with hγdef
  have hγΩ : ∀ s, |s| < ε / 2 → ((1 : Circle), ((0 : ℝ), endCoord b s)) ∈ ΩF := fun s hs =>
    ⟨by rw [abs_zero, one_mul]; exact hδ0, hwin0 s hs⟩
  have hγsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Ioo (-δ₀) δ₀) := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ∞
        (fun s : ℝ => ((1 : Circle), ((0 : ℝ), endCoord b s))) :=
      contMDiff_const.prodMk
        ((contDiff_const.prodMk (contDiff_endCoord_comp contDiff_id b)).contMDiff)
    exact (Pr.rows.edge.proj_smooth.comp hj).comp_contMDiffOn (hFsm.comp hc.contMDiffOn
      fun s hs => hγΩ s (rcb_interval_abs hs hδ₀ε))
  have hγ0 : γ 0 = e.1 := hcentralProj 1
  have hφγ : ∀ s, |s| < ε / 2 → φ (γ s) = endCoord b s := fun s hs =>
    (hFval _ (hγΩ s hs).1 (hγΩ s hs).2).1
  obtain ⟨Ud, hUde, hUd⟩ := Pr.rows.labelledTubes.descended_smooth e
  have hdγ0 : Pr.rows.labelledTubes.descended e (γ 0) = 0 := by
    have hx := hcentralRim 1
    rw [hrimFib] at hx
    obtain ⟨y', hy', hy'e⟩ := hx
    have hy'b : Pr.rows.circle.proj y' ∈ Pr.rows.labelledTubes.base e := by
      rw [mem_preimage, mem_singleton_iff] at hy'
      rw [hy']
      exact Pr.rows.labelledTubes.rimBase_mem e
    have hface := Pr.rows.labelledTubes.face_eq e y' hy'b
    rw [mem_preimage, mem_singleton_iff] at hy'
    rw [hy', Pr.rows.labelledTubes.chart_center e] at hface
    have hd := hdesc (F ((1 : Circle), ((0 : ℝ), endCoord b 0)))
      (hfibTube (hrimFib ▸ hcentralRim 1))
    rw [← hy'e] at hd
    change Pr.rows.labelledTubes.descended e (γ 0) = 0
    rw [hγdef]
    simp only
    rw [← hd, ← hface]
  have hcomp_eq : (Pr.rows.edgeModels.componentEquiv (.inl i)) = e.component := by
    refine Component.eq_of_mem (z := e.1) ?_
      (mem_connectedComponentIn (Pr.rows.edge.frontier_cbase_subset e.2))
    rw [← Pr.rows.edgeModels.intervalBase_range i, he1]
    exact mem_range_self _
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ Pr.rows.labelledTubes.descended e (γ s) := by
    have hm : Ioo (0 : ℝ) (min δ₀ 1) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)
    filter_upwards [hm] with s hs
    have hsδ : s < δ₀ := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hs1 : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _)
    have hsε : |s| < ε / 2 := by rw [abs_of_pos hs.1]; exact hsδ.trans_le hδ₀ε
    set x := j (F ((1 : Circle), ((0 : ℝ), endCoord b s))) with hx
    have hxT : (x : W.Carrier) ∈ Pr.rows.circle.tube (Pr.rows.labelledTubes.base e) :=
      (hbox 1 0 (endCoord b s) (by rw [sub_zero, abs_zero]; exact hη)
        (by rw [endCoord_sub_zero, abs_of_pos hs.1]; exact hsδ.trans_le hδ₀η)).2
    have hxlev : Pr.rows.edge.height x = Pr.rows.edge.level := by
      have h := (hFval _ (hγΩ s hsε).1 (hγΩ s hsε).2).2
      simp only [neg_zero] at h
      exact (sub_eq_zero.mp h).symm
    have hIcc : endCoord b s ∈ Icc (0 : ℝ) 1 := endCoord_mem_Icc b ⟨hs.1.le, hs1.le⟩
    have hxproj : Pr.rows.edge.proj x = Pr.rows.edgeModels.intervalBase i ⟨endCoord b s, hIcc⟩ :=
      hφinj (hjV _) (hrange (mem_range_self _)) (by rw [hφβ]; exact hφγ s hsε)
    have hxwhole : (x : W.Carrier) ∈ Pr.rows.edge.wholeComponent e.component := by
      refine ⟨x, ⟨?_, hxlev.le⟩, rfl⟩
      rw [← hcomp_eq, ← Pr.rows.edgeModels.intervalBase_range i, hxproj]
      exact mem_range_self _
    obtain ⟨y', hy', hy'e⟩ := hxT
    have hside := (Pr.rows.labelledTubes.edge_side hy').mp (hy'e ▸ hxwhole)
    have hface := Pr.rows.labelledTubes.face_eq e y' hy'
    have hd := hdesc _ (hy'e ▸ ⟨y', hy', rfl⟩ :
      (x : W.Carrier) ∈ Pr.rows.circle.tube (Pr.rows.labelledTubes.base e))
    have h2 : 0 ≤ Pr.rows.slim.residualFn (Pr.rows.junctions.horizontal e) (x : W.Carrier) := by
      rw [← hy'e, ← hface]
      exact hside.1
    rw [hd] at h2
    exact h2
  have ha : (if b then (-1 : ℝ) else 1) ≠ 0 := by
    cases b <;> norm_num
  obtain ⟨l₁, hl₁, hprof⟩ := DifferentialGeometry.Topology.Manifold.exists_endProfile_of_curve (N := Pr.rows.edge.Base) Ud.isOpen hUd
    (by rw [hγ0]; exact hUde) hδ₀ hγsm hV hφ (by rw [hγ0, he1]; exact hrange (mem_range_self _))
    ha (fun s hs => by
      rw [hφγ s (rcb_interval_abs hs hδ₀ε), endCoord_affine])
    (by rw [hγ0]; exact Pr.rows.labelledTubes.descended_regular e) hdγ0 hpos hδ₀
  obtain ⟨l₂, hl₂, hcorner⟩ := Pr.exists_cornerChartScale safe e
  set lam : ℝ := min (min l₁ l₂) (min (δ / 4) (η / 4)) with hlamdef
  have hlam : 0 < lam := lt_min (lt_min hl₁ hl₂) (lt_min (div_pos hδ0 (by norm_num)) (div_pos hη (by norm_num)))
  have hlam1 : lam ≤ l₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hlam2 : lam ≤ l₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hlamδ : lam ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hlamη : lam ≤ η / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨τ, hτc, hτ0, hτy⟩ := hprof lam hlam hlam1
  obtain ⟨κ, hκs, hκv, hκch, hκ0, hκt, hκbox, hκnf, hκoth⟩ := hcorner lam hlam hlam2
  have hscaleδ : 3 * lam < δ ∧ 2 * lam < δ := rcb_scale_bounds hlam hlamδ
  have hscaleη : 3 * lam < η := (rcb_scale_bounds hlam hlamη).1
  have hτabs : ∀ y ∈ Icc (-3 : ℝ) 3, |τ y| < δ₀ := by
    intro y hy
    exact abs_lt.mpr
      ⟨by linarith only [(hτy y hy).2.2.1, hδ₀],
        by linarith only [(hτy y hy).2.2.2, hδ₀]⟩
  have hτw : ∀ y ∈ Icc (-3 : ℝ) 3, endCoord b (τ y) ∈ Ioo (-(ε / 2)) (1 + ε / 2) := fun y hy =>
    hwin0 _ ((hτabs y hy).trans_le hδ₀ε)
  obtain ⟨hGsm, hGinj, hGimm, hGval⟩ :=
    rimParamReparam_props (P := fun y : Y => φ (Pr.rows.edge.proj (j y)))
      (B := fun y : Y => Pr.rows.edge.level - Pr.rows.edge.height (j y)) hg Fl hFl hFlP hFlB C
      hδ1 hδr hC hCinj hCimm hCP hCU hlam hscaleδ.1 hτc (fun y hy => (hτy y hy).2.1) b hτw
  set G := rimParam Fl C 1 ∘ rimReparam lam τ b with hGdef
  have hIcc3 : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 → p.2.2 ∈ Icc (-3 : ℝ) 3 := fun p hp =>
    ⟨(abs_lt.mp hp.2).1.le, (abs_lt.mp hp.2).2.le⟩
  have hGtube : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 →
      (j (G p) : W.Carrier) ∈ Pr.rows.circle.tube (Pr.rows.labelledTubes.base e) := by
    intro p hp
    have hy := hτy _ (hIcc3 p hp)
    refine (hbox p.1 (lam * p.2.1) (endCoord b (τ p.2.2)) ?_ ?_).2
    · rw [sub_zero, abs_mul, abs_of_pos hlam]
      calc
        lam * |p.2.1| < lam * 3 := mul_lt_mul_of_pos_left hp.1 hlam
        _ = 3 * lam := mul_comm _ _
        _ < η := hscaleη
    · rw [endCoord_sub_zero]
      exact (hτabs _ (hIcc3 p hp)).trans_le hδ₀η
  have hGh : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 →
      Pr.rows.edge.height (j (G p)) - Pr.rows.edge.level = lam * p.2.1 := by
    intro p hp
    have h := (hGval p hp).2
    calc
      Pr.rows.edge.height (j (G p)) - Pr.rows.edge.level =
          -(Pr.rows.edge.level - Pr.rows.edge.height (j (G p))) := (neg_sub _ _).symm
      _ = lam * p.2.1 := by rw [h, neg_neg]
  have hGres : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 →
      Pr.rows.slim.residualFn (Pr.rows.junctions.horizontal e) (j (G p)) = lam * p.2.2 := by
    intro p hp
    have hy := hτy _ (hIcc3 p hp)
    have hτε : |τ p.2.2| < ε / 2 :=
      (hτabs _ (hIcc3 p hp)).trans_le hδ₀ε
    have hproj : Pr.rows.edge.proj (j (G p)) = γ (τ p.2.2) :=
      hφinj (hjV _) (hjV _) (by rw [(hGval p hp).1, hφγ _ hτε])
    rw [hdesc _ (hGtube p hp), hproj]
    exact hy.1
  have hGproj : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 →
      ∃ hx : (j (G p) : W.Carrier) ∈ Pr.rows.circle.domain,
        Pr.rows.circle.proj ⟨j (G p), hx⟩ = κ p.2 := by
    intro p hp
    obtain ⟨hxd, -, -, hpr⟩ := Pr.rows.proj_eq_chart_symm e (hGtube p hp) (j (G p)).2
      (hGh p hp) (hGres p hp)
    refine ⟨hxd, ?_⟩
    rw [hpr, hκv]
    rfl
  have h23 : ∀ v : ℝ × ℝ, v ∈ rimBox 2 → v ∈ rimBox 3 := fun v hv =>
    ⟨hv.1.trans (by norm_num), hv.2.trans (by norm_num)⟩
  obtain ⟨χ, hχs, hχv⟩ := exists_rimChart_of_param ι hιs G
    (hGsm.mono fun p hp => h23 p.2 hp) (hGinj.mono fun p hp => h23 p.2 hp)
    (fun p hp => hGimm p (h23 p.2 hp))
  have hχj : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 2 → χ p = (j (G p) : W.Carrier) :=
    fun p hp => (hχv p hp).trans (hιj _)
  have hκsrc : ∀ v ∈ rimBox 3, κ v ∈ (Pr.rows.labelledTubes.chart e).source := by
    intro v hv
    rw [hκv]
    exact (Pr.rows.labelledTubes.chart e).toPartialEquiv.map_target
      (hκbox v (abs_le.mpr ⟨(abs_lt.mp hv.1).1.le, (abs_lt.mp hv.1).2.le⟩)
        (abs_le.mpr ⟨(abs_lt.mp hv.2).1.le, (abs_lt.mp hv.2).2.le⟩)).1
  have hχproj : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 2 →
      ∃ hx : χ p ∈ Pr.rows.circle.domain, Pr.rows.circle.proj ⟨χ p, hx⟩ = κ p.2 := by
    intro p hp
    obtain ⟨hxd, hpr⟩ := hGproj p (h23 _ hp)
    have heq := hχj p hp
    refine ⟨heq ▸ hxd, ?_⟩
    have h1 : (⟨χ p, heq ▸ hxd⟩ : Pr.rows.circle.domain) = ⟨j (G p), hxd⟩ := Subtype.ext heq
    rw [h1]
    exact hpr
  have htarget : χ.target = Pr.rows.circle.tube (κ '' rimBox 2) :=
    rcb_target_of_projection Pr κ χ hκs hχs hχproj
  have hχ0 : ∀ θ : Circle, χ (θ, (0, 0)) = H.map (circleRimPoint θ, iccEnd b) := by
    intro θ
    rw [hχj (θ, (0, 0)) ⟨by norm_num, by norm_num⟩, hHm]
    congr 2
    change F (rimReparam lam τ b (θ, ((0 : ℝ), (0 : ℝ)))) = _
    simp only [rimReparam, mul_zero, hτ0]
    exact hcentral θ
  have hplane : ∀ θ : Circle, ‖planeOfCircle θ‖ = 1 := by
    intro θ
    unfold planeOfCircle
    rw [LinearIsometryEquiv.norm_map]
    exact Circle.norm_coe θ
  have hprod : RimProductAt χ H b := by
    refine ⟨2, by norm_num, le_rfl, LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)),
      fun x => 1 + lam * x, τ, contDiff_const.add (contDiff_const.mul contDiff_id), hτc,
      by simp, hτ0, fun x hx => ⟨?_, ?_⟩,
      fun y hy => (hτy y (rcb_widen_Icc ⟨(by norm_num : (-2 : ℝ) ≤ 0).trans hy.1, hy.2.le⟩)).2.1, ?_⟩
    · exact rcb_radial_pos hlam hlamδ hδ1 hx.1.le
    · have hd : HasDerivAt (fun x : ℝ => 1 + lam * x) (lam * 1) x :=
        ((hasDerivAt_id x).const_mul lam).const_add 1
      rw [hd.deriv, mul_one]
      exact hlam
    · intro θ x y w t hx hx' hy hy' hw ht
      have hxy : (x, y) ∈ rimBox 2 :=
        ⟨abs_lt.mpr ⟨hx, hx'.trans_lt (by norm_num)⟩, abs_lt.mpr ⟨(by norm_num : (-2 : ℝ) < 0).trans_le hy, hy'⟩⟩
      have hρ : 0 < 1 + lam * x := rcb_radial_pos hlam hlamδ hδ1 hx.le
      have hnw : ‖(w : EuclideanSpace ℝ (Fin 2))‖ = 1 + lam * x := by
        rw [hw, norm_smul, LinearIsometryEquiv.coe_refl, id_eq, hplane, mul_one,
          Real.norm_of_nonneg hρ.le]
      obtain ⟨hCw, hHmw⟩ := hHmC w t (by
        rw [hnw]
        calc
          1 - δ < 1 - 2 * lam := sub_lt_sub_left hscaleδ.2 1
          _ ≤ 1 + lam * x := by
            simpa only [sub_eq_add_neg] using add_le_add (le_refl (1 : ℝ)) (rcb_radial_lower hlam hx.le))
      have hpol : rimPolar 1 (θ, lam * x) = (w : EuclideanSpace ℝ (Fin 2)) := by
        rw [hw]
        simp [rimPolar]
      have hG : G (θ, (x, y)) = Hm (w, t) := by
        rw [hHmw]
        change F (rimReparam lam τ b (θ, (x, y))) = _
        simp only [rimReparam, ← ht]
        rw [hFdef]
        unfold rimParam
        simp only
        rw [hpol, flowExt_of_mem Fl hCw]
      rw [hχj (θ, (x, y)) hxy, hHm, hG]
  have hbox2 : ∀ v ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, |v.1| ≤ 3 ∧ |v.2| ≤ 3 := fun v hv =>
    ⟨abs_le.mpr (rcb_widen_Icc hv.1), abs_le.mpr (rcb_widen_Icc hv.2)⟩
  have hclos : closure χ.target ⊆ safe.corner e := by
    set K2 : Set Pr.rows.circle.Base :=
      (fun v : ℝ × ℝ => (Pr.rows.labelledTubes.chart e).toPartialEquiv.symm (lam • v)) ''
        (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) with hK2
    have hK2c : IsCompact K2 := by
      refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
      refine (Pr.rows.labelledTubes.chart e).symm.contMDiffOn.continuousOn.comp
        (continuous_const_smul lam).continuousOn ?_
      intro v hv
      exact (hκbox v (hbox2 v hv).1 (hbox2 v hv).2).1
    have hT2c : IsCompact (Pr.rows.circle.tube K2) := Pr.rows.circle.isCompact_tube hK2c
    have hsub1 : χ.target ⊆ Pr.rows.circle.tube K2 := by
      rw [htarget]
      apply Pr.rows.circle.tube_mono
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, ⟨⟨(abs_lt.mp hv.1).1.le, (abs_lt.mp hv.1).2.le⟩,
        ⟨(abs_lt.mp hv.2).1.le, (abs_lt.mp hv.2).2.le⟩⟩, (hκv v).symm⟩
    have hsub2 : Pr.rows.circle.tube K2 ⊆ safe.corner e := by
      apply Pr.rows.circle.tube_mono
      rintro _ ⟨v, hv, rfl⟩
      exact (hκbox v (hbox2 v hv).1 (hbox2 v hv).2).2
    exact (closure_minimal hsub1 hT2c.isClosed).trans hsub2
  have hraw : χ.target ⊆ Pr.rows.labelledTubes.tube e := by
    rw [htarget]
    apply Pr.rows.circle.tube_mono
    rintro _ ⟨v, hv, rfl⟩
    have h := hκsrc v (h23 v hv)
    rwa [Pr.rows.labelledTubes.chart_source e] at h
  have hlabel : χ '' {p | p.2 = (0, 0)} =
      (fun x : ClosedCell 2 => H.map (x, iccEnd b)) '' diskRim := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p = (p.1, (0, 0)) := Prod.ext rfl hp
      rw [hp', hχ0]
      exact ⟨circleRimPoint p.1, circleRimPoint_mem_diskRim _, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨θ, rfl⟩ := exists_circleRimPoint_eq hw
      exact ⟨(θ, (0, 0)), rfl, hχ0 θ⟩
  have hheight : ∀ p ∈ χ.source, ∃ hx : χ p ∈ Pr.rows.edge.source,
      Pr.rows.edge.height ⟨χ p, hx⟩ - Pr.rows.edge.level = lam * p.2.1 := by
    intro p hp
    have hp2 := (hχs p).mp hp
    have heq := hχj p hp2
    refine ⟨heq ▸ (j (G p)).2, ?_⟩
    have h1 : (⟨χ p, heq ▸ (j (G p)).2⟩ : Pr.rows.edge.source) = j (G p) := Subtype.ext heq
    rw [h1]
    exact hGh p (h23 _ hp2)
  have hhor : ∀ p ∈ χ.source, Pr.rows.slim.residualFn (Pr.rows.junctions.horizontal e) (χ p) =
      lam * p.2.2 := by
    intro p hp
    have hp2 := (hχs p).mp hp
    rw [hχj p hp2]
    exact hGres p (h23 _ hp2)
  exact ⟨lam, κ, χ, hlam, hκs, hκch, hκ0, hκt, hκnf, hκoth, hχs,
    fun p hp => hχproj p ((hχs p).mp hp), htarget, hlabel, hprod, hclos, hheight, hhor, hraw⟩

end PerEnd

theorem PreparedGraphManifoldRows.exists_handleRimCharts (Pr : PreparedGraphManifoldRows W E)
    (safe : SafeNeighbourhoods Pr.rows) (i : Fin Pr.rows.edgeModels.intervalCount) :
    ∃ H : EdgeHandle W,
      range H.map =
        Pr.rows.edge.wholeComponent (Pr.rows.edgeModels.componentEquiv (.inl i)) ∧
      (∀ w t, ∃ hx : H.map (w, t) ∈ Pr.rows.edge.source,
        Pr.rows.edge.proj ⟨H.map (w, t), hx⟩ = Pr.rows.edgeModels.intervalBase i t) ∧
      (∀ t, range (fun w => H.map (w, t)) =
        Pr.rows.edge.disk (Pr.rows.edgeModels.intervalBase i t)) ∧
      (∀ t, (fun w => H.map (w, t)) '' diskRim =
        Pr.rows.edge.rim (Pr.rows.edgeModels.intervalBase i t)) ∧
      ∀ b : Bool,
        ∃ (lam : ℝ) (κ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) Pr.rows.circle.Base ∞)
          (χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞),
          0 < lam ∧
          κ.source = rimBox 3 ∧
          (∀ v ∈ rimBox 3, Pr.rows.labelledTubes.chart (Pr.rows.edgeModels.endpointEquiv (i, b))
            (κ v) = lam • v) ∧
          κ (0, 0) = Pr.rows.junctions.rimBase (Pr.rows.edgeModels.endpointEquiv (i, b)).1 ∧
          κ.target ⊆ (safe.cornerBase (Pr.rows.edgeModels.endpointEquiv (i, b)) : Set _) ∩
            (Pr.globalFaces.base : Set Pr.rows.circle.Base) ∧
          (∀ v ∈ rimBox 3,
            Pr.globalFaces.fn (Pr.globalFaces.actualFace.symm
                (.vertical (Pr.rows.edgeModels.endpointEquiv (i, b)).component)) (κ v) =
              -(lam * v.1) ∧
            Pr.globalFaces.fn (Pr.globalFaces.actualFace.symm (.horizontal
                (Pr.rows.junctions.horizontal (Pr.rows.edgeModels.endpointEquiv (i, b))))) (κ v) =
              -(lam * v.2)) ∧
          (∀ f v, f ≠ Pr.globalFaces.actualFace.symm
                (.vertical (Pr.rows.edgeModels.endpointEquiv (i, b)).component) →
            f ≠ Pr.globalFaces.actualFace.symm (.horizontal
                (Pr.rows.junctions.horizontal (Pr.rows.edgeModels.endpointEquiv (i, b)))) →
            v ∈ rimBox 3 → Pr.globalFaces.fn f (κ v) < 0) ∧
          (∀ p, p ∈ χ.source ↔ p.2 ∈ rimBox 2) ∧
          (∀ p ∈ χ.source, ∃ hx : χ p ∈ Pr.rows.circle.domain,
            Pr.rows.circle.proj ⟨χ p, hx⟩ = κ p.2) ∧
          χ.target = Pr.rows.circle.tube (κ '' rimBox 2) ∧
          χ '' {p | p.2 = (0, 0)} = (fun x : ClosedCell 2 => H.map (x, iccEnd b)) '' diskRim ∧
          RimProductAt χ H b ∧
          closure χ.target ⊆ safe.corner (Pr.rows.edgeModels.endpointEquiv (i, b)) ∧
          (∀ p ∈ χ.source, ∃ hx : χ p ∈ Pr.rows.edge.source,
            Pr.rows.edge.height ⟨χ p, hx⟩ - Pr.rows.edge.level = lam * p.2.1) ∧
          (∀ p ∈ χ.source, Pr.rows.slim.residualFn
            (Pr.rows.junctions.horizontal (Pr.rows.edgeModels.endpointEquiv (i, b))) (χ p) =
              lam * p.2.2) ∧
          χ.target ⊆ Pr.rows.labelledTubes.tube (Pr.rows.edgeModels.endpointEquiv (i, b)) := by
  obtain ⟨V, hV, φ, ε, hε, hrange, hφ, hφβ, hφinj, -, -, hrest⟩ :=
    Pr.rows.edgeModels.exists_flowEdgeHandle i
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞
    (M := W.pieceInterior (edgeSlab Pr.rows.edge V hV))
  have _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (W.pieceInterior (edgeSlab Pr.rows.edge V hV)) :=
    DifferentialGeometry.Manifold.interiorIsManifold W.model ∞
  obtain ⟨H, Hm, hHm, hwhole, hproj, hdisk, hrim, δ, r', U, Fl, C, hδ0, hδ1, hδr, hFl, -, -,
    hFlP, hFlB, hC, hCinj, hCimm, hCP, hCU, hHmC⟩ := hrest
  have _ : Nonempty (W.pieceInterior (edgeSlab Pr.rows.edge V hV)) :=
    ⟨Hm (⟨0, by simp⟩, iccEnd false)⟩
  obtain ⟨ι, hιs, hιv⟩ := DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_pieceInterior
    W.model (W.pieceInterior (edgeSlab Pr.rows.edge V hV))
  have hj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) W.model ∞
      (edgeSlabIncl Pr.rows.edge V hV) :=
    (contMDiff_inclusion (pieceInterior_edgeSlab_le Pr.rows.edge V hV)).comp
      (DifferentialGeometry.Manifold.contMDiff_interiorAtlas_id
      W.model ∞ (M := W.pieceInterior (edgeSlab Pr.rows.edge V hV)))
  refine ⟨H, hwhole, hproj, hdisk, hrim, fun b => ?_⟩
  exact Pr.exists_endRimChart safe i b hV hφ hφinj hφβ hrange hε
    (edgeSlabIncl Pr.rows.edge V hV) hj (fun y => y.2.1.snd) ι hιs (fun y => hιv y) H Hm hHm
    (hrim (iccEnd b)) Fl C hδ0 hδ1 hδr hFl hFlP hFlB hC hCinj hCimm hCP hCU hHmC

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

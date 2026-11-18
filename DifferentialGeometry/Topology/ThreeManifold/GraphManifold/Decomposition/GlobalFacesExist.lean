module

public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.FaceFunctions
public import DifferentialGeometry.Analysis.Calculus.SupportedMultiplication
public import DifferentialGeometry.Analysis.FiniteSum.WeightedSum
public import DifferentialGeometry.Topology.Manifold.Corner.DefiningFunctions
public import DifferentialGeometry.Topology.Ehresmann.SideBoundaryInterval
public import DifferentialGeometry.Topology.Manifold.Corner
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesSign
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceAtlas
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners
public import DifferentialGeometry.Analysis.Calculus.Manifold.MFDeriv

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem exists_globalFaceFunctions (Rw : Rows W E) :
    Nonempty (GlobalFaceFunctionsWithLocalCorners Rw) := by
  classical
  have hfin := Rw.finite_circleFace
  have hfinE := Rw.finite_edgeEnd
  have hatl := fun e => Rw.exists_corner_atlas e
  choose V hpV hVb hVK hVa hVb' hVo using hatl
  set X : Rw.edge.EdgeEnd → Rw.circle.Base → ℝ := fun e c => (Rw.labelledTubes.chart e c).1
  set Y : Rw.edge.EdgeEnd → Rw.circle.Base → ℝ := fun e c => (Rw.labelledTubes.chart e c).2
  have hsrc : ∀ e, ∀ c ∈ V e, c ∈ (Rw.labelledTubes.chart e).source := fun e c hc => by
    rw [Rw.labelledTubes.chart_source]
    exact hVb e hc
  have hreg := fun e c (hc : c ∈ V e) => DifferentialGeometry.Analysis.mfderiv_chart_coords_regular (Rw.labelledTubes.chart e)
    (hsrc e c hc)
  have hcen := Rw.labelledTubes.chart_center
  obtain ⟨base, fn, hKb, hsm, hzr, hbase, hface, hdepth, hind, hdouble, hcan⟩ :=
    DifferentialGeometry.Geometry.Boundary.DefiningFunction.exists_globalFaceFunctions_kernel (M := Rw.circle.Base) (K := Rw.circle.cbase)
      Rw.circle.cbase_compact (fun f => Rw.baseTrace f)
      (fun f => (Rw.isCompact_baseTrace f).isClosed) (fun f c hc => hc.1)
      (fun c hcK hcB => by
        by_contra hint
        have hfr : c ∈ frontier Rw.circle.cbase := ⟨subset_closure hcK, hint⟩
        rw [Rw.frontier_cbase_eq_iUnion_baseTrace] at hfr
        obtain ⟨f, hf⟩ := mem_iUnion.1 hfr
        exact hcB f hf)
      (fun e => Rw.junctions.rimBase e.1) Rw.rimBase_injective
      (fun e => .vertical e.component) (fun e => .horizontal (Rw.junctions.horizontal e))
      (fun e h => by cases h) (fun e => (V e : Set Rw.circle.Base)) (fun e => (V e).isOpen) hpV
      X Y
      (fun e => ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp_contMDiffOn
        (Rw.labelledTubes.chart e).contMDiffOn_toFun).mono fun c hc => hsrc e c hc)
      (fun e => ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp_contMDiffOn
        (Rw.labelledTubes.chart e).contMDiffOn_toFun).mono fun c hc => hsrc e c hc)
      (fun e => by simp only [X, hcen e]) (fun e => by simp only [Y, hcen e])
      (fun e c hc => (hreg e c hc).1) (fun e c hc => (hreg e c hc).2.1)
      (fun e => (hreg e _ (hpV e)).2.2)
      (fun e c hc hX hY => by
        apply (Rw.labelledTubes.chart e).toPartialEquiv.injOn (hsrc e c hc)
          (hsrc e _ (hpV e))
        rw [hcen e]
        exact Prod.ext hX hY)
      hVK
      (fun e c hc => hVa e c hc)
      (fun e c hc => hVb' e c hc)
      (fun e g h1 h2 => hVo e g h1 h2)
      (fun c f g hfg hf hg => by
        obtain ⟨e, he, -⟩ := Rw.label_classification hf hg hfg
        exact ⟨e, he.symm⟩)
      (fun f c hc hsing => by
        have hfr : c ∈ frontier Rw.circle.cbase := by
          rw [Rw.frontier_cbase_eq_iUnion_baseTrace]
          exact mem_iUnion.2 ⟨f, hc⟩
        obtain ⟨U, hcU, L, φ, hL, -, -, hφ, hsurj, hcb, -⟩ := Rw.labelled_baseTrace_atlas hfr
        have hfL : f ∈ L := (hL f).2 hc
        have hLf : ∀ g ∈ L, g = f := fun g hg => by
          by_contra h
          exact hsing g h ((hL g).1 hg)
        obtain ⟨hsmf, -, hBf⟩ := hφ f hfL
        refine ⟨U, U.isOpen, hcU, φ f, hsmf, fun h0 => ?_, fun y hy => ?_, fun y hy hyK => ?_⟩
        · obtain ⟨w, hw⟩ := hsurj fun _ : L => (1 : ℝ)
          have h1 : DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (φ f) c w = 1 := congrFun hw ⟨f, hfL⟩
          have h2 : DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (φ f) c = 0 := h0
          rw [h2] at h1
          exact zero_ne_one (h1 : (0 : ℝ) = 1)
        · have h := Set.ext_iff.1 hcb y
          simp only [mem_inter_iff, mem_ofPred_eq] at h
          constructor
          · intro hyK
            exact (h.1 ⟨hyK, hy⟩).2 f hfL
          · intro hle
            exact (h.2 ⟨hy, fun g hg => (hLf g hg).symm ▸ hle⟩).1
        · have h := Set.ext_iff.1 hBf y
          simp only [mem_inter_iff, mem_ofPred_eq] at h
          constructor
          · intro h0
            exact (h.2 ⟨hy, hyK, h0⟩).1
          · intro hyB
            exact (h.1 ⟨hyB, hy⟩).2.2)
  exact ⟨{
    base := base
    cbase_subset := hKb
    Face := Rw.CircleFace
    finite := hfin
    actualFace := Equiv.refl _
    fn := fn
    smooth := hsm
    zero_regular := hzr
    base_eq := hbase
    face_eq := hface
    depth_le_two := hdepth
    double_independent := hind
    double_registered := fun c hc f f' hff' hf hf' => by
      obtain ⟨e, he, hlab, hneg⟩ := hdouble c hc f f' hff' hf hf'
      exact ⟨e, he, hlab, hneg⟩
    canonical_near_corner := fun e => by
      obtain ⟨O, hpO, hOsub, hOF⟩ := hcan e
      exact ⟨O, hpO, fun c hc => ⟨(hOsub hc).1, hVb e (hOsub hc).2⟩, hOF⟩ }⟩

theorem exists_prepared (Rw : Rows W E) : ∃ Pr : PreparedGraphManifoldRows W E, Pr.rows = Rw :=
  ⟨⟨Rw, (exists_globalFaceFunctions Rw).some⟩, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

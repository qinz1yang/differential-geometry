module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Topology.ThreeManifold.BallEmbeddingIsotopyObstruction
public import DifferentialGeometry.Topology.Manifold.AmbientIsotopy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def ballChartIsotopicAwayFromCompact {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (b b' : BallChart 3 (𝓡 3) U) (C : Set U) : Prop :=
  ∃ (J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) (K : Set U),
    IsCompact K ∧ Disjoint K C ∧ J 0 = Diffeomorph.refl ThreeModel U ∞ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J q.1).symm q.2) ∧
    (∀ t, Set.EqOn (J t) (id : U → U) Kᶜ) ∧
    (∀ t, Set.EqOn (J t).symm (id : U → U) Kᶜ) ∧
    ∀ x ∈ Metric.closedBall (0 : ThreeSpace) 1, J 1 (b.chart x) = b'.chart x

def ballChartStraighteningAwayFromCompact : Prop :=
  ∀ (U : Type u) [TopologicalSpace U] [ChartedSpace ThreeSpace U]
    [IsManifold ThreeModel ∞ U] (b b' : BallChart 3 (𝓡 3) U) (C : Set U),
    IsCompact C →
    Disjoint (b.chart '' Metric.closedBall (0 : ThreeSpace) 1) C →
    Disjoint (b'.chart '' Metric.closedBall (0 : ThreeSpace) 1) C →
    ballChartIsotopicAwayFromCompact b b' C

protected theorem BallEmbeddingAmbientIsotopic.trans {ι : Type u} {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} {e e' e'' : ι → OrientedBallEmbedding U o}
    (h : BallEmbeddingAmbientIsotopic ι U o e e')
    (h' : BallEmbeddingAmbientIsotopic ι U o e' e'') :
    BallEmbeddingAmbientIsotopic ι U o e e'' := by
  obtain ⟨J, hJ0, hJc, hJi, K, hK, hKfix, hKfixi, r, hr0, hr1, hJmatch⟩ := h
  obtain ⟨J', hJ'0, hJ'c, hJ'i, K', hK', hK'fix, hK'fixi, r', hr'0, hr'1, hJ'match⟩ := h'
  obtain ⟨h0, hc, hi, hfix, hfixi, hcomp⟩ :=
    DifferentialGeometry.Topology.Manifold.ambientIsotopyConcat_isAmbientIsotopy
      (I := ThreeModel) (M := U) hJ0 hJ'0 hJc hJ'c hJi hJ'i hKfix hK'fix
  refine ⟨DifferentialGeometry.Topology.Manifold.ambientIsotopyConcat J J',
    h0, hc, hi, K ∪ K', hK.union hK', hfix, hfixi,
    min r r', lt_min hr0 hr'0, (min_le_left r r').trans hr1, ?_⟩
  intro i x hx
  rw [hcomp,
    hJmatch i x (_root_.Metric.closedBall_subset_closedBall (min_le_left r r') hx),
    hJ'match i x (_root_.Metric.closedBall_subset_closedBall (min_le_right r r') hx)]

theorem ballEmbeddingAmbientIsotopic_of_ballChartStraighteningAwayFromCompact
    (h : ballChartStraighteningAwayFromCompact.{u}) {ι : Type u} [Finite ι] {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o)
    (he : ∀ i j, i ≠ j →
      Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1))
    (he' : ∀ i j, i ≠ j →
      Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) :
    BallEmbeddingAmbientIsotopic ι U o e e' := by
  let E : ι → BallChart 3 (𝓡 3) U :=
    fun i => ⟨(e i).chart, (e i).closedBall_subset_source⟩
  let E' : ι → BallChart 3 (𝓡 3) U :=
    fun i => ⟨(e' i).chart, (e' i).closedBall_subset_source⟩
  have hE : ∀ i, (E i).chart = (e i).chart := fun _ => rfl
  have hE' : ∀ i, (E' i).chart = (e' i).chart := fun _ => rfl
  have hdisj : ∀ i j, i ≠ j →
      Disjoint ((E i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((E j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    rw [hE i, hE j]
    exact he i j hij
  have hdisj' : ∀ i j, i ≠ j →
      Disjoint ((E' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((E' j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    rw [hE' i, hE' j]
    exact he' i j hij
  obtain ⟨H, K, hH0, hHc, hHi, hK, hKfix, hKfixi, hmatch⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_ambientIsotopy_matching_finite_family
      (n := 3) (I := 𝓡 3) (M := U) E E' hdisj hdisj' (by
        intro b b' C hC hb hb'
        exact h U b b' C hC hb hb')
  refine ⟨H, hH0, hHc, hHi, K, hK, hKfix, hKfixi, 1, by norm_num, le_rfl, fun i x hx => ?_⟩
  exact hmatch i x hx

theorem ballEmbeddingIsotopy_of_ballChartStraighteningAwayFromCompact
    (h : ballChartStraighteningAwayFromCompact.{u}) : ballEmbeddingIsotopy.{u} := by
  rw [ballEmbeddingIsotopy_iff_ambientIsotopic]
  intro ι _ U _ _ _ _ _ o e e' he he'
  exact ballEmbeddingAmbientIsotopic_of_ballChartStraighteningAwayFromCompact h o e e' he he'

theorem ballChartIsotopicAwayFromCompact_self {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] (b : BallChart 3 (𝓡 3) U) :
    ballChartIsotopicAwayFromCompact b b ∅ := by
  refine ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, ∅, isCompact_empty, by simp, rfl,
    contMDiff_snd, contMDiff_snd, ?_, ?_, ?_⟩
  · intro t x hx
    rfl
  · intro t x hx
    rfl
  · intro x hx
    rfl

theorem ballChartIsotopicAwayFromCompact_affine {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [T2Space U]
    (c : BallChart 3 (𝓡 3) U) (hr : 0 < Real.exp (-1))
    (hs : ‖(0 : ThreeSpace)‖ + 2 * Real.exp (-1) ≤ 2) :
    ballChartIsotopicAwayFromCompact c (c.affine 0 (Real.exp (-1)) hr hs) ∅ := by
  obtain ⟨J, hJc, hJi, hJ0, hJrad, K, hK, -, -, hKfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorphs_contracting_embedded_closedBall
      (φ := c.chart) (r := 2) (by norm_num) c.closedBall_subset_source isOpen_univ
      (subset_univ _)
  refine ⟨J, K, hK, by simp, hJ0, hJc, hJi, (fun t x hx => (hKfix t x hx).1),
    (fun t x hx => (hKfix t x hx).2), fun x hx => ?_⟩
  rw [BallChart.affine_apply c 0 (Real.exp (-1)) hr hs x, zero_add]
  exact hJrad 1 x zero_le_one (_root_.Metric.closedBall_subset_closedBall (by norm_num) hx)

theorem not_ballEmbeddingAmbientIsotopy : ¬ ballEmbeddingAmbientIsotopy.{u} := by
  intro h
  let M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3 :=
    DifferentialGeometry.Topology.standardThreeSphereLift.{u}.toClosedOrientedManifold
  let c : DifferentialGeometry.Topology.OrientedBallChart M :=
    DifferentialGeometry.Topology.orientedBallChart
      DifferentialGeometry.Topology.standardThreeSphereLift.{u}
  set s : ThreeSpace := (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hsdef
  set s' : ThreeSpace := (3 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with hs'def
  set z : ThreeSpace := (7 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hzdef
  set x : ThreeSpace := (-(2 / 5) : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hxdef
  have hnorm : ‖s‖ = 3 / 2 := by
    rw [hsdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp
  have hnorm' : ‖s'‖ = 3 / 2 := by
    rw [hs'def, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp
  have hznorm : ‖z‖ = 7 / 5 := by
    rw [hzdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 5)]
    simp
  have hxnorm : ‖x‖ = 2 / 5 := by
    rw [hxdef, norm_smul]
    simp
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hs : ‖s‖ + 2 * (1 / 4 : ℝ) ≤ 2 := by rw [hnorm]; norm_num
  have hs' : ‖s'‖ + 2 * (1 / 4 : ℝ) ≤ 2 := by rw [hnorm']; norm_num
  have hbig : 1 + (1 / 4 : ℝ) < ‖s‖ := by rw [hnorm]; norm_num
  have hbig' : 1 + (1 / 4 : ℝ) < ‖s'‖ := by rw [hnorm']; norm_num
  let d : DifferentialGeometry.Topology.OrientedBallChart M := c.affine s (1 / 4) hr hs
  let d' : DifferentialGeometry.Topology.OrientedBallChart M := c.affine s' (1 / 4) hr hs'
  let eFin : Fin 2 → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then OrientedBallEmbedding.ofOrientedBallChart c
      else OrientedBallEmbedding.ofOrientedBallChart d
  let eFin' : Fin 2 → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then OrientedBallEmbedding.ofOrientedBallChart c
      else OrientedBallEmbedding.ofOrientedBallChart d'
  let e : ULift.{u, 0} (Fin 2) → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => eFin i.down
  let e' : ULift.{u, 0} (Fin 2) → OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => eFin' i.down
  have hchartc : (OrientedBallEmbedding.ofOrientedBallChart c).chart = c.chart := rfl
  have hchartd : (OrientedBallEmbedding.ofOrientedBallChart d).chart = d.chart := rfl
  have hchartd' : (OrientedBallEmbedding.ofOrientedBallChart d').chart = d'.chart := rfl
  have hdisjc : Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      (d.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    disjoint_chart_image_closedBall_affine c s (1 / 4) hr hs hbig
  have hdisjc' : Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      (d'.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    disjoint_chart_image_closedBall_affine c s' (1 / 4) hr hs' hbig'
  have he0 : eFin 0 = OrientedBallEmbedding.ofOrientedBallChart c := by simp [eFin]
  have he1 : eFin 1 = OrientedBallEmbedding.ofOrientedBallChart d := by simp [eFin]
  have he0' : eFin' 0 = OrientedBallEmbedding.ofOrientedBallChart c := by simp [eFin']
  have he1' : eFin' 1 = OrientedBallEmbedding.ofOrientedBallChart d' := by simp [eFin']
  have hdisjFin : Pairwise fun i j : Fin 2 =>
      Disjoint ((eFin i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((eFin j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [he0, he1, hchartc, hchartd] using hdisjc
    · simpa [he0, he1, hchartc, hchartd] using hdisjc.symm
    · exact absurd rfl hij
  have hdisjFin' : Pairwise fun i j : Fin 2 =>
      Disjoint ((eFin' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((eFin' j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [he0', he1', hchartc, hchartd'] using hdisjc'
    · simpa [he0', he1', hchartc, hchartd'] using hdisjc'.symm
    · exact absurd rfl hij
  have hdisj : Pairwise fun i j : ULift.{u, 0} (Fin 2) =>
      Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    fun i j hij => hdisjFin (i := i.down) (j := j.down) fun hd => hij (ULift.down_injective hd)
  have hdisj' : Pairwise fun i j : ULift.{u, 0} (Fin 2) =>
      Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    fun i j hij => hdisjFin' (i := i.down) (j := j.down) fun hd => hij (ULift.down_injective hd)
  obtain ⟨H, -, -, -, -, K, -, -, -, hball⟩ :=
    h (ULift.{u, 0} (Fin 2)) M.Carrier M.orientation e e' hdisj hdisj'
  have he1e : e (ULift.up 1) = OrientedBallEmbedding.ofOrientedBallChart d := by
    simp [e, eFin]
  have he0e : e (ULift.up 0) = OrientedBallEmbedding.ofOrientedBallChart c := by
    simp [e, eFin]
  have he1'e : e' (ULift.up 1) = OrientedBallEmbedding.ofOrientedBallChart d' := by
    simp [e', eFin']
  have he0'e : e' (ULift.up 0) = OrientedBallEmbedding.ofOrientedBallChart c := by
    simp [e', eFin']
  have hz2 : z ∈ Metric.closedBall (0 : ThreeSpace) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hznorm]
    norm_num
  have hx2 : x ∈ Metric.closedBall (0 : ThreeSpace) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hxnorm]
    norm_num
  have hvec : s + (1 / 4 : ℝ) • x = z := by
    rw [hsdef, hxdef, hzdef]
    simp only [smul_smul, ← add_smul]
    norm_num
  have hsame : (e (ULift.up 1)).chart x = (e (ULift.up 0)).chart z := by
    rw [he1e, he0e, hchartd, hchartc,
      DifferentialGeometry.Topology.OrientedBallChart.affine_apply c s (1 / 4) hr hs x, hvec]
  have hEq : (e' (ULift.up 1)).chart x = (e' (ULift.up 0)).chart z := by
    have h1 := hball (ULift.up 1) x hx2
    have h0 := hball (ULift.up 0) z hz2
    rw [hsame] at h1
    exact h1.symm.trans h0
  have hsrc : s' + (1 / 4 : ℝ) • x ∈ c.chart.source := by
    apply c.closedBall_subset_source
    rw [Metric.mem_closedBall, dist_zero_right]
    have hquarter : ‖(1 / 4 : ℝ) • x‖ = (1 / 4) * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc ‖s' + (1 / 4 : ℝ) • x‖ ≤ ‖s'‖ + ‖(1 / 4 : ℝ) • x‖ := norm_add_le _ _
      _ = ‖s'‖ + (1 / 4) * ‖x‖ := by rw [hquarter]
      _ ≤ 3 / 2 + (1 / 4) * (2 / 5) := by rw [hnorm', hxnorm]
      _ ≤ 2 := by norm_num
  have hsrc0 : z ∈ c.chart.source := by
    apply c.closedBall_subset_source
    rw [Metric.mem_closedBall, dist_zero_right, hznorm]
    norm_num
  rw [he1'e, he0'e, hchartd', hchartc,
    DifferentialGeometry.Topology.OrientedBallChart.affine_apply c s' (1 / 4) hr hs' x] at hEq
  have hvec' : s' + (1 / 4 : ℝ) • x = z :=
    c.chart.toPartialEquiv.injOn hsrc hsrc0 hEq
  have hne : s' + (1 / 4 : ℝ) • x ≠ z := by
    intro hcontra
    have hc := congrArg (fun y : ThreeSpace => y 1) hcontra
    rw [hs'def, hxdef, hzdef] at hc
    simp at hc
  exact hne hvec'

end DifferentialGeometry.Topology.ThreeManifold

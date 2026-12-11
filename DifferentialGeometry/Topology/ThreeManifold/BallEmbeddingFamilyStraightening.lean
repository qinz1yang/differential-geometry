module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Topology.Manifold.AmbientIsotopy
public import DifferentialGeometry.Topology.Manifold.Reconstruction
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.BallMarkingIsotopy
public import DifferentialGeometry.Topology.Manifold.SupportedIsotopy

open DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.ThreeManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

theorem eqOn_symm_of_eqOn_compl {Φ : Diffeomorph I I M M ∞} {K : Set M}
    (h : Set.EqOn Φ id Kᶜ) : Set.EqOn Φ.symm id Kᶜ := by
  intro x hx
  have h1 : Φ x = x := h hx
  calc Φ.symm x = Φ.symm (Φ x) := by rw [h1]
    _ = x := Φ.symm_apply_apply x

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

def BallEmbeddingAmbientIsotopic (ι : Type u) (U : Type u) [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o) : Prop :=
  ∃ H : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞,
    H 0 = Diffeomorph.refl ThreeModel U ∞ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => H q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (H q.1).symm q.2) ∧
    ∃ K : Set U, IsCompact K ∧
      (∀ t, Set.EqOn (H t) (id : U → U) Kᶜ) ∧
      (∀ t, Set.EqOn (H t).symm (id : U → U) Kᶜ) ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i : ι, ∀ x : ThreeSpace,
        x ∈ Metric.closedBall 0 r → H 1 ((e i).chart x) = (e' i).chart x

def SupportedBallEmbeddingIsotopy (ι : Type u) (U : Type u) [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o) : Prop :=
  ∃ (J : ι → ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) (V : ι → Set U) (r : ℝ),
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J i q.1 q.2)) ∧
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J i q.1).symm q.2)) ∧
    (∀ i, J i 0 = Diffeomorph.refl ThreeModel U ∞) ∧
    (∀ i, IsCompact (V i)) ∧
    (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
    (∀ i t, Set.EqOn (J i t) (id : U → U) (V i)ᶜ) ∧
    0 < r ∧ r ≤ 1 ∧
    (∀ i, ∀ x : ThreeSpace, x ∈ Metric.closedBall 0 r →
      J i 1 ((e i).chart x) = (e' i).chart x) ∧
    (∀ i j, i ≠ j → ∀ x : ThreeSpace, x ∈ Metric.closedBall 0 r →
      (e i).chart x ∉ V j)

theorem ballEmbeddingIsotopy_iff_ambientIsotopic :
    Reconstruction.ballEmbeddingIsotopy.{u} ↔
      ∀ (ι : Type u) [Fintype ι] (U : Type u) [TopologicalSpace U]
        [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [T2Space U] [ConnectedSpace U]
        (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o),
        (Pairwise fun i j =>
          Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
            ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) →
        (Pairwise fun i j =>
          Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
            ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) →
        BallEmbeddingAmbientIsotopic ι U o e e' :=
  Iff.rfl

theorem ballEmbeddingAmbientIsotopic_of_supportedBallEmbeddingIsotopy {ι : Type u} [Finite ι]
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} {e e' : ι → Reconstruction.OrientedBallEmbedding U o}
    (h : SupportedBallEmbeddingIsotopy ι U o e e') :
    BallEmbeddingAmbientIsotopic ι U o e e' := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨J, V, r, hJc, hJi, hJ0, hVc, hVd, hVfix, hr0, hr1, hJ1, havoid⟩ := h
  have hfix : ∀ (i : ι) (t : ℝ) (x : U), x ∉ V i → (J i t) x = x ∧ (J i t).symm x = x :=
    fun i t x hx =>
      ⟨by simpa using hVfix i t hx, by
        have hx' : (J i t) x = x := by simpa using hVfix i t hx
        calc (J i t).symm x = (J i t).symm ((J i t) x) := by rw [hx']
          _ = x := (J i t).symm_apply_apply x⟩
  refine ⟨fun t => diffeomorphList J
      (Finset.univ : Finset ι).toList (fun _ => t),
    ConnectedSum.diffeomorphList_univ_diagonal_zero J hJ0,
    ConnectedSum.contMDiff_diffeomorphList_univ_diagonal J hJc,
    ConnectedSum.contMDiff_diffeomorphList_univ_diagonal_symm J hJi,
    ⋃ i, V i, isCompact_iUnion hVc, ?_, ?_, r, hr0, hr1, ?_⟩
  · intro t x hx
    exact ConnectedSum.diffeomorphList_diagonal_apply_eq_of_forall_notMem
      J V hfix (Finset.univ : Finset ι).toList (fun _ => t) (y := x)
      (fun i _ hyi => hx (Set.mem_iUnion.mpr ⟨i, hyi⟩))
  · intro t x hx
    exact eqOn_symm_of_eqOn_compl
      (Φ := diffeomorphList J
        (Finset.univ : Finset ι).toList (fun _ => t))
      (K := ⋃ i, V i)
      (fun y hy =>
        ConnectedSum.diffeomorphList_diagonal_apply_eq_of_forall_notMem
          J V hfix (Finset.univ : Finset ι).toList (fun _ => t) (y := y)
          (fun i _ hyi => hy (Set.mem_iUnion.mpr ⟨i, hyi⟩))) hx
  · intro i x hx
    have hmem : i ∈ (Finset.univ : Finset ι).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
    rw [ConnectedSum.diffeomorphList_diagonal_one_apply_eq_of_disjoint_support
      J V hVd hfix (Finset.univ : Finset ι).toList (Finset.nodup_toList _) hmem
      (fun j _ hji => havoid i j (Ne.symm hji) x hx)]
    exact hJ1 i x hx

theorem ballEmbeddingIsotopy_of_supportedBallEmbeddingIsotopy
    (h : ∀ (ι : Type u) [Fintype ι] (U : Type u) [TopologicalSpace U]
      [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [T2Space U] [ConnectedSpace U]
      (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o),
      SupportedBallEmbeddingIsotopy ι U o e e') :
    Reconstruction.ballEmbeddingIsotopy.{u} := by
  rw [ballEmbeddingIsotopy_iff_ambientIsotopic]
  intro ι _ U _ _ _ _ _ o e e' _ _
  exact ballEmbeddingAmbientIsotopic_of_supportedBallEmbeddingIsotopy (h ι U o e e')

theorem supportedBallEmbeddingIsotopy_self {ι : Type u} {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e : ι → Reconstruction.OrientedBallEmbedding U o) :
    SupportedBallEmbeddingIsotopy ι U o e e :=
  ⟨fun _ _ => Diffeomorph.refl ThreeModel U ∞, fun _ => ∅, 1, fun _ => contMDiff_snd,
    fun _ => contMDiff_snd, fun _ => rfl, fun _ => isCompact_empty, fun _ _ _ => by simp,
    fun _ _ _ _ => rfl, by norm_num, le_rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ => by simp⟩

theorem ballEmbeddingAmbientIsotopic_self {ι : Type u} {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e : ι → Reconstruction.OrientedBallEmbedding U o) :
    BallEmbeddingAmbientIsotopic ι U o e e :=
  ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, rfl, contMDiff_snd, contMDiff_snd,
    ∅, isCompact_empty, fun _ _ _ => rfl, fun _ _ _ => rfl, 1, by norm_num, le_rfl,
    fun _ _ _ => rfl⟩

theorem ballEmbeddingAmbientIsotopic_of_isEmpty {ι : Type u} [IsEmpty ι] {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o) :
    BallEmbeddingAmbientIsotopic ι U o e e' :=
  ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, rfl, contMDiff_snd, contMDiff_snd,
    ∅, isCompact_empty, fun _ _ _ => rfl, fun _ _ _ => rfl, 1, by norm_num, le_rfl,
    fun i => isEmptyElim i⟩

theorem supportedBallEmbeddingIsotopy_of_isEmpty {ι : Type u} [IsEmpty ι]
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o) :
    SupportedBallEmbeddingIsotopy ι U o e e' :=
  ⟨fun _ _ => Diffeomorph.refl ThreeModel U ∞, fun _ => ∅, 1, fun _ => contMDiff_snd,
    fun _ => contMDiff_snd, fun _ => rfl, fun _ => isCompact_empty, fun _ _ _ => by simp,
    fun _ _ _ _ => rfl, by norm_num, le_rfl, fun i => isEmptyElim i,
    fun i => isEmptyElim i⟩

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.Manifold.Reconstruction.OrientedBallEmbedding

universe u
def ofOrientedBallChart
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    (c : DifferentialGeometry.Topology.OrientedBallChart M) :
    OrientedBallEmbedding M.Carrier M.orientation where
  chart := c.chart
  closedBall_subset_source := c.closedBall_subset_source
  preserves_orientation := c.preserves_orientation

end DifferentialGeometry.Topology.Manifold.Reconstruction.OrientedBallEmbedding

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem ballEmbeddingAmbientIsotopic_of_ballMarkingIsotopic
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    (I : Type u) (B B' : DifferentialGeometry.Topology.BallMarking M I)
    (h : B.Isotopic B') :
    BallEmbeddingAmbientIsotopic I M.Carrier M.orientation
      (fun i => Reconstruction.OrientedBallEmbedding.ofOrientedBallChart (B.ball i))
      (fun i => Reconstruction.OrientedBallEmbedding.ofOrientedBallChart (B'.ball i)) := by
  obtain ⟨H, hHc, hHi, hH0, hH1⟩ := h
  refine ⟨H, hH0, hHc, hHi, Set.univ, isCompact_univ, ?_, ?_, 1, by norm_num, le_rfl,
    fun i x hx => hH1 i x (_root_.Metric.closedBall_subset_closedBall (by norm_num) hx)⟩
  · intro t x hx
    exact absurd (Set.mem_univ x) hx
  · intro t x hx
    exact absurd (Set.mem_univ x) hx

theorem ballEmbeddingAmbientIsotopic_standardThreeSphere :
    BallEmbeddingAmbientIsotopic PUnit
      DifferentialGeometry.Topology.standardThreeSphereLift.{u}.Carrier
      DifferentialGeometry.Topology.standardThreeSphereLift.{u}.orientation
      (fun _ => Reconstruction.OrientedBallEmbedding.ofOrientedBallChart
        (DifferentialGeometry.Topology.orientedBallChart
          DifferentialGeometry.Topology.standardThreeSphereLift.{u}))
      (fun _ => Reconstruction.OrientedBallEmbedding.ofOrientedBallChart
        (DifferentialGeometry.Topology.OrientedBallChart.affine
          (DifferentialGeometry.Topology.orientedBallChart
            DifferentialGeometry.Topology.standardThreeSphereLift.{u})
          (0 : ThreeSpace) (1 / 2) (by norm_num) (by norm_num))) := by
  exact ballEmbeddingAmbientIsotopic_of_ballMarkingIsotopic PUnit _ _
    (DifferentialGeometry.Topology.BallMarking.singleton_isotopic_of_affine
      (DifferentialGeometry.Topology.orientedBallChart
        DifferentialGeometry.Topology.standardThreeSphereLift.{u})
      (0 : ThreeSpace) (1 / 2) (by norm_num) (by norm_num))

end DifferentialGeometry.Topology.ThreeManifold

open Set Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U]
  [IsManifold ThreeModel ∞ U] {o : ManifoldOrientation ThreeModel U 3}

theorem not_supportedBallEmbeddingIsotopy_swap {ι : Type u} [DecidableEq ι]
    (e : ι → Reconstruction.OrientedBallEmbedding U o) (i j : ι) (hij : i ≠ j)
    (hne : (e i).chart (0 : ThreeSpace) ≠ (e j).chart (0 : ThreeSpace)) :
    ¬ SupportedBallEmbeddingIsotopy ι U o e
      (fun k => if k = i then e j else if k = j then e i else e k) := by
  rintro ⟨J, V, r, -, -, -, -, hVd, hVfix, hr, -, hJ1, havoid⟩
  have hmem : (0 : ThreeSpace) ∈ Metric.closedBall (0 : ThreeSpace) r :=
    Metric.mem_closedBall_self hr.le
  exact DifferentialGeometry.Topology.Manifold.not_supported_equiv_swap
    (fun k => (J k 1).toEquiv) V (fun k => (e k).chart 0) hij hne
    (fun k y hy => by simpa using hVfix k 1 hy)
    (fun k l hkl => havoid k l hkl 0 hmem)
    ⟨by simpa [hij] using hJ1 i 0 hmem,
      by simpa [hij.symm] using hJ1 j 0 hmem⟩

theorem disjoint_chart_image_closedBall_affine
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    (c : DifferentialGeometry.Topology.OrientedBallChart M)
    (s : ThreeSpace) (r : ℝ) (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) (hbig : 1 + r < ‖s‖) :
    Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      ((c.affine s r hr hs).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx'1 : ‖x'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'
  have hxs : x ∈ c.chart.source :=
    c.closedBall_subset_source (by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith)
  have hsx's : s + r • x' ∈ c.chart.source :=
    c.closedBall_subset_source (by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖s + r • x'‖ ≤ ‖s‖ + ‖r • x'‖ := norm_add_le _ _
        _ = ‖s‖ + r * ‖x'‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ ≤ ‖s‖ + r * 1 := by nlinarith [norm_nonneg s]
        _ ≤ 2 := by nlinarith)
  have hkey : (c.affine s r hr hs).chart x' = c.chart (s + r • x') :=
    DifferentialGeometry.Topology.OrientedBallChart.affine_apply c s r hr hs x'
  have hinj : x = s + r • x' :=
    c.chart.toPartialEquiv.injOn hxs hsx's (hxx'.symm.trans hkey)
  have hsub : x - r • x' = s := by rw [hinj]; simp
  have hnorm : ‖s‖ = ‖x - r • x'‖ := by rw [hsub]
  have hle : ‖x - r • x'‖ ≤ 1 + r := by
    calc ‖x - r • x'‖ ≤ ‖x‖ + ‖r • x'‖ := norm_sub_le _ _
      _ = ‖x‖ + r * ‖x'‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ ≤ 1 + r * 1 := by nlinarith [norm_nonneg x, norm_nonneg x']
      _ = 1 + r := by ring
  have : ‖s‖ ≤ 1 + r := by rw [hnorm]; exact hle
  linarith

theorem not_supportedBallEmbeddingIsotopy_standardThreeSphere :
    ∃ (e e' : Fin 2 → Reconstruction.OrientedBallEmbedding
        (DifferentialGeometry.Topology.standardThreeSphereLift.{0}).Carrier
        (DifferentialGeometry.Topology.standardThreeSphereLift.{0}).orientation),
      (Pairwise fun i j => Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) ∧
      (Pairwise fun i j => Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) ∧
      ¬ SupportedBallEmbeddingIsotopy (Fin 2)
        (DifferentialGeometry.Topology.standardThreeSphereLift.{0}).Carrier
        (DifferentialGeometry.Topology.standardThreeSphereLift.{0}).orientation e e' := by
  let M : DifferentialGeometry.Topology.ClosedOrientedManifold.{0} 3 :=
    DifferentialGeometry.Topology.standardThreeSphereLift.{0}.toClosedOrientedManifold
  let c : DifferentialGeometry.Topology.OrientedBallChart M :=
    DifferentialGeometry.Topology.orientedBallChart
      DifferentialGeometry.Topology.standardThreeSphereLift.{0}
  set s : ThreeSpace := (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hsdef
  have hnorm : ‖s‖ = 3 / 2 := by
    rw [hsdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp
  have hs : ‖s‖ + 2 * (1 / 8 : ℝ) ≤ 2 := by rw [hnorm]; norm_num
  have hbig : 1 + (1 / 8 : ℝ) < ‖s‖ := by rw [hnorm]; norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    have h1 : ‖s‖ = 0 := by rw [h0, norm_zero]
    rw [hnorm] at h1
    norm_num at h1
  let d : DifferentialGeometry.Topology.OrientedBallChart M :=
    c.affine s (1 / 8) (by norm_num) hs
  have hdisj : Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      (d.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    disjoint_chart_image_closedBall_affine c s (1 / 8) (by norm_num) hs hbig
  have hne : d.chart (0 : ThreeSpace) ≠ c.chart (0 : ThreeSpace) :=
    DifferentialGeometry.Topology.affine_chart_zero_ne c s (1 / 8)
      (by norm_num) hs hs0
  let e : Fin 2 → Reconstruction.OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c
      else Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d
  let e' : Fin 2 → Reconstruction.OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d
      else Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c
  have h0 : e 0 = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c := by simp [e]
  have h1 : e 1 = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d := by simp [e]
  have h1' : e' 1 = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c := by simp [e']
  have h0' : e' 0 = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d := by simp [e']
  have hchartc : (Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c).chart = c.chart := rfl
  have hchartd : (Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d).chart = d.chart := rfl
  have hswap : (fun k : Fin 2 =>
      if k = 0 then e 1 else if k = 1 then e 0 else e k) = e' := by
    funext k
    fin_cases k <;> simp [h0, h1, h0', h1']
  have hdisj_e : Pairwise fun i j : Fin 2 =>
      Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [h0, h1, hchartc, hchartd] using hdisj
    · simpa [h0, h1, hchartc, hchartd] using hdisj.symm
    · exact absurd rfl hij
  have hdisj_e' : Pairwise fun i j : Fin 2 =>
      Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
        ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [h0', h1', hchartc, hchartd] using hdisj.symm
    · simpa [h0', h1', hchartc, hchartd] using hdisj
    · exact absurd rfl hij
  refine ⟨e, e', ?_, ?_, ?_⟩
  · exact hdisj_e
  · exact hdisj_e'
  · rw [← hswap]
    refine not_supportedBallEmbeddingIsotopy_swap e 0 1 (by decide) ?_
    simpa [h0, h1, hchartc, hchartd] using hne.symm

theorem not_forall_supportedBallEmbeddingIsotopy :
    ¬ (∀ (ι : Type) [Fintype ι] (U : Type) [TopologicalSpace U]
        [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
        (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o),
        SupportedBallEmbeddingIsotopy ι U o e e') := by
  rintro h
  obtain ⟨e, e', -, -, hbad⟩ := not_supportedBallEmbeddingIsotopy_standardThreeSphere
  exact hbad (h (Fin 2) _ _ e e')

theorem not_forall_supportedBallEmbeddingIsotopy_universal :
    ¬ (∀ (ι : Type u) [Fintype ι] (U : Type u) [TopologicalSpace U]
        [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [T2Space U] [ConnectedSpace U]
        (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o),
        SupportedBallEmbeddingIsotopy ι U o e e') := by
  rintro h
  let M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3 :=
    DifferentialGeometry.Topology.standardThreeSphereLift.{u}.toClosedOrientedManifold
  let c : DifferentialGeometry.Topology.OrientedBallChart M :=
    DifferentialGeometry.Topology.orientedBallChart
      DifferentialGeometry.Topology.standardThreeSphereLift.{u}
  set s : ThreeSpace := (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hsdef
  have hnorm : ‖s‖ = 3 / 2 := by
    rw [hsdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp
  have hs : ‖s‖ + 2 * (1 / 8 : ℝ) ≤ 2 := by rw [hnorm]; norm_num
  have hbig : 1 + (1 / 8 : ℝ) < ‖s‖ := by rw [hnorm]; norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    have h1 : ‖s‖ = 0 := by rw [h0, norm_zero]
    rw [hnorm] at h1
    norm_num at h1
  let d : DifferentialGeometry.Topology.OrientedBallChart M :=
    c.affine s (1 / 8) (by norm_num) hs
  have hne : d.chart (0 : ThreeSpace) ≠ c.chart (0 : ThreeSpace) :=
    DifferentialGeometry.Topology.affine_chart_zero_ne c s (1 / 8) (by norm_num) hs hs0
  let e : ULift.{u, 0} (Fin 2) → Reconstruction.OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i.down = 0 then Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c
      else Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d
  let e' : ULift.{u, 0} (Fin 2) → Reconstruction.OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i.down = 0 then Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d
      else Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c
  have hswap : (fun k : ULift.{u, 0} (Fin 2) => if k = ULift.up 0 then e (ULift.up 1)
      else if k = ULift.up 1 then e (ULift.up 0) else e k) = e' := by
    funext k
    obtain ⟨n⟩ := k
    fin_cases n <;> simp [e, e']
  have hfrontier := h (ULift.{u, 0} (Fin 2)) M.Carrier M.orientation e e'
  rw [← hswap] at hfrontier
  refine not_supportedBallEmbeddingIsotopy_swap e (ULift.up 0) (ULift.up 1) (by simp) ?_ hfrontier
  have h0 : e (ULift.up 0) = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c := by simp [e]
  have h1 : e (ULift.up 1) = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d := by simp [e]
  have hchartc : (Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c).chart = c.chart := rfl
  have hchartd : (Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d).chart = d.chart := rfl
  simpa [h0, h1, hchartc, hchartd] using hne.symm

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Homotopy.LoopModel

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
    {o : ManifoldOrientation ThreeModel U 3} {e e' e'' : ι → Reconstruction.OrientedBallEmbedding U o}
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
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → Reconstruction.OrientedBallEmbedding U o)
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
    (h : ballChartStraighteningAwayFromCompact.{u}) : Reconstruction.ballEmbeddingIsotopy.{u} := by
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

theorem not_ballEmbeddingAmbientIsotopy : ¬ Reconstruction.ballEmbeddingAmbientIsotopy.{u} := by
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
  let eFin : Fin 2 → Reconstruction.OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c
      else Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d
  let eFin' : Fin 2 → Reconstruction.OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => if i = 0 then Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c
      else Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d'
  let e : ULift.{u, 0} (Fin 2) → Reconstruction.OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => eFin i.down
  let e' : ULift.{u, 0} (Fin 2) → Reconstruction.OrientedBallEmbedding M.Carrier M.orientation :=
    fun i => eFin' i.down
  have hchartc : (Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c).chart = c.chart := rfl
  have hchartd : (Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d).chart = d.chart := rfl
  have hchartd' : (Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d').chart = d'.chart := rfl
  have hdisjc : Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      (d.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    disjoint_chart_image_closedBall_affine c s (1 / 4) hr hs hbig
  have hdisjc' : Disjoint (c.chart '' Metric.closedBall (0 : ThreeSpace) 1)
      (d'.chart '' Metric.closedBall (0 : ThreeSpace) 1) :=
    disjoint_chart_image_closedBall_affine c s' (1 / 4) hr hs' hbig'
  have he0 : eFin 0 = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c := by simp [eFin]
  have he1 : eFin 1 = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d := by simp [eFin]
  have he0' : eFin' 0 = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c := by simp [eFin']
  have he1' : eFin' 1 = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d' := by simp [eFin']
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
  have he1e : e (ULift.up 1) = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d := by
    simp [e, eFin]
  have he0e : e (ULift.up 0) = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c := by
    simp [e, eFin]
  have he1'e : e' (ULift.up 1) = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart d' := by
    simp [e', eFin']
  have he0'e : e' (ULift.up 0) = Reconstruction.OrientedBallEmbedding.ofOrientedBallChart c := by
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

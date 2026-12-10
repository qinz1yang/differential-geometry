module

public import DifferentialGeometry.Topology.Manifold.AffineBallIsotopy
public import DifferentialGeometry.Topology.Manifold.BallChartAffine
public import DifferentialGeometry.Topology.Manifold.BallChartScale
public import DifferentialGeometry.Topology.Manifold.DiffeomorphFamily
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.BallChartTransitionOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.BallMarking
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Filter Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

abbrev ThreeManifold.ConnectedSum.E₃ := EuclideanSpace ℝ (Fin 3)

namespace BallMarking

variable {M : ClosedOrientedManifold.{u} 3} {I : Type u} [Fintype I] (B B' : BallMarking M I)

def Transport : Prop :=
  ∃ Φ : Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞,
    ∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, Φ ((B.ball i).chart x) = (B'.ball i).chart x

def Isotopic : Prop :=
  ∃ H : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞,
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M.Carrier => H q.1 q.2) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × M.Carrier => (H q.1).symm q.2) ∧
    H 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞ ∧
    ∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, H 1 ((B.ball i).chart x) = (B'.ball i).chart x

namespace Transport

omit [Fintype I] in
protected theorem refl : B.Transport B :=
  ⟨Diffeomorph.refl (𝓡 3) M.Carrier ∞, fun _ _ _ => rfl⟩

end Transport

namespace Isotopic

omit [Fintype I] in
protected theorem refl : B.Isotopic B :=
  ⟨fun _ => Diffeomorph.refl (𝓡 3) M.Carrier ∞, contMDiff_snd, contMDiff_snd, rfl,
    fun _ _ _ => rfl⟩

end Isotopic

omit [Fintype I] in
theorem Isotopic.toTransport (h : B.Isotopic B') : B.Transport B' := by
  obtain ⟨H, -, -, -, hH⟩ := h
  exact ⟨H 1, hH⟩

omit [Fintype I] in
theorem transport_to_ballChart (h : B.Transport B') (i : I) :
    Manifold.BallChartTransport (B.ball i).toBallChart (B'.ball i).toBallChart := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ, hΦ i⟩

omit [Fintype I] in
theorem transport_of_ballChartTransport [Subsingleton I] {i : I}
    (h : Manifold.BallChartTransport (B.ball i).toBallChart (B'.ball i).toBallChart) :
    B.Transport B' := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ, fun j x hx => by rw [Subsingleton.elim j i]; exact hΦ x hx⟩

omit [Fintype I] in
theorem transport_iff_ballChartTransport [Subsingleton I] (i : I) :
    B.Transport B' ↔
      Manifold.BallChartTransport (B.ball i).toBallChart (B'.ball i).toBallChart :=
  ⟨fun h => B.transport_to_ballChart B' h i, fun h => B.transport_of_ballChartTransport B' h⟩

omit [Fintype I] in
theorem isotopic_to_ballChart (h : B.Isotopic B') (i : I) :
    Manifold.BallChartIsotopic (B.ball i).toBallChart (B'.ball i).toBallChart := by
  obtain ⟨H, hH, hHi, hH0, hH1⟩ := h
  exact ⟨H, hH, hHi, hH0, hH1 i⟩

omit [Fintype I] in
theorem isotopic_of_ballChartIsotopic [Subsingleton I] {i : I}
    (h : Manifold.BallChartIsotopic (B.ball i).toBallChart (B'.ball i).toBallChart) :
    B.Isotopic B' := by
  obtain ⟨H, hH, hHi, hH0, hH1⟩ := h
  exact ⟨H, hH, hHi, hH0, fun j x hx => by rw [Subsingleton.elim j i]; exact hH1 x hx⟩

omit [Fintype I] in
theorem isotopic_iff_ballChartIsotopic [Subsingleton I] (i : I) :
    B.Isotopic B' ↔
      Manifold.BallChartIsotopic (B.ball i).toBallChart (B'.ball i).toBallChart :=
  ⟨fun h => B.isotopic_to_ballChart B' h i, fun h => B.isotopic_of_ballChartIsotopic B' h⟩

end BallMarking

def connectedBallMarkingIsotopy : Prop :=
  ∀ (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier] (I : Type u) [Fintype I]
    (B B' : BallMarking M I), B.Isotopic B'

theorem BallMarking.forall_isotopic_singleton_iff (M : ClosedOrientedManifold.{u} 3) :
    (∀ B B' : BallMarking M PUnit, B.Isotopic B') ↔
      ∀ c c' : OrientedBallChart M,
        Manifold.BallChartIsotopic c.toBallChart c'.toBallChart := by
  constructor
  · intro h c c'
    have hc := h (BallMarking.singleton c) (BallMarking.singleton c')
    exact BallMarking.isotopic_to_ballChart _ _ hc PUnit.unit
  · intro h B B'
    exact BallMarking.isotopic_of_ballChartIsotopic B B'
      (h (B.ball PUnit.unit) (B'.ball PUnit.unit))

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.ConnectedSum

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem mem_of_mem_of_fixes_compl {ι : Type*} {U : ι → Set M}
    {i : ι} {D : Diffeomorph I I M M ∞} {y : M}
    (hfix : ∀ z ∉ U i, D z = z ∧ D.symm z = z) (hy : y ∈ U i) : D y ∈ U i := by
  by_contra hc
  have h2 : D.symm (D y) = D y := (hfix (D y) hc).2
  have h3 : D y = y := h2 ▸ Diffeomorph.symm_apply_apply D y
  exact hc (h3.symm ▸ hy)

theorem diffeomorphList_diagonal_apply_eq_of_forall_notMem {ι : Type*}
    (d : ι → ℝ → Diffeomorph I I M M ∞) (U : ι → Set M)
    (hfix : ∀ i t x, x ∉ U i → d i t x = x ∧ (d i t).symm x = x)
    (l : List ι) (t : ι → ℝ) {y : M} (hy : ∀ i ∈ l, y ∉ U i) :
    DifferentialGeometry.Topology.Manifold.diffeomorphList d l t y = y := by
  revert hy
  induction l with
  | nil => intro hy; rfl
  | cons a rest ih =>
    intro hy
    change DifferentialGeometry.Topology.Manifold.diffeomorphList d rest t ((d a (t a)) y) = y
    rw [(hfix a (t a) y (hy a (List.mem_cons.mpr (Or.inl rfl)))).1]
    exact ih (fun i hi ↦ hy i (List.mem_cons.mpr (Or.inr hi)))

theorem diffeomorphList_diagonal_one_apply_eq_of_disjoint_support {ι : Type*}
    (d : ι → ℝ → Diffeomorph I I M M ∞) (U : ι → Set M)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hfix : ∀ i t x, x ∉ U i → d i t x = x ∧ (d i t).symm x = x)
    (l : List ι) (hl : l.Nodup) {i : ι} (hi : i ∈ l) {y : M}
    (hy : ∀ j ∈ l, j ≠ i → y ∉ U j) :
    DifferentialGeometry.Topology.Manifold.diffeomorphList d l (fun _ ↦ (1 : ℝ)) y = d i 1 y := by
  revert hl hi hy
  induction l with
  | nil => intro hl hi hy; exact absurd hi (by simp)
  | cons a rest ih =>
    intro hl hi hy
    have hn := List.nodup_cons.mp hl
    change DifferentialGeometry.Topology.Manifold.diffeomorphList d rest (fun _ ↦ (1 : ℝ)) ((d a 1) y) = d i 1 y
    by_cases hai : a = i
    · rw [← hai] at hy ⊢
      refine diffeomorphList_diagonal_apply_eq_of_forall_notMem d U hfix rest
        (fun _ ↦ (1 : ℝ)) ?_
      intro j hj
      have hja : j ≠ a := fun h ↦ hn.1 (h ▸ hj)
      by_cases hya : y ∈ U a
      · exact Set.disjoint_left.mp (hdisj a j (Ne.symm hja))
          (mem_of_mem_of_fixes_compl (hfix a 1) hya)
      · rw [(hfix a 1 y hya).1]
        exact hy j (List.mem_cons.mpr (Or.inr hj)) hja
    · rw [(hfix a 1 y (hy a (List.mem_cons.mpr (Or.inl rfl)) hai)).1]
      have hinew : i ∈ rest := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hai
        · exact h
      exact ih hn.2 hinew (fun j hj hji ↦ hy j (List.mem_cons.mpr (Or.inr hj)) hji)

variable {ι : Type*} [Fintype ι]

theorem diffeomorphList_univ_diagonal_zero (d : ι → ℝ → Diffeomorph I I M M ∞)
    (hzero : ∀ i, d i 0 = Diffeomorph.refl I M ∞) :
    DifferentialGeometry.Topology.Manifold.diffeomorphList d (Finset.univ : Finset ι).toList (fun _ ↦ (0 : ℝ)) =
      Diffeomorph.refl I M ∞ :=
  DifferentialGeometry.Topology.Manifold.diffeomorphList_zero d hzero _

theorem contMDiff_diffeomorphList_univ_diagonal (d : ι → ℝ → Diffeomorph I I M M ∞)
    (hd : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ d i p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M ↦
        DifferentialGeometry.Topology.Manifold.diffeomorphList d (Finset.univ : Finset ι).toList (fun _ ↦ q.1) q.2) := by
  have hdiag : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ι → ℝ) ∞
      (fun q : ℝ × M ↦ (fun _ : ι ↦ q.1 : ι → ℝ)) := by
    rw [contMDiff_pi_module_iff]
    exact fun _ ↦ contMDiff_fst
  exact (DifferentialGeometry.Topology.Manifold.contMDiff_diffeomorphList d hd _).comp (hdiag.prodMk contMDiff_snd)

theorem contMDiff_diffeomorphList_univ_diagonal_symm (d : ι → ℝ → Diffeomorph I I M M ∞)
    (hdi : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ (d i p.1).symm p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M ↦
        (DifferentialGeometry.Topology.Manifold.diffeomorphList d (Finset.univ : Finset ι).toList (fun _ ↦ q.1)).symm q.2) := by
  have hdiag : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ι → ℝ) ∞
      (fun q : ℝ × M ↦ (fun _ : ι ↦ q.1 : ι → ℝ)) := by
    rw [contMDiff_pi_module_iff]
    exact fun _ ↦ contMDiff_fst
  exact (DifferentialGeometry.Topology.Manifold.contMDiff_diffeomorphList_symm d hdi _).comp (hdiag.prodMk contMDiff_snd)

end DifferentialGeometry.Topology.ThreeManifold.ConnectedSum

namespace DifferentialGeometry.Topology

universe u


variable {M : ClosedOrientedManifold.{u} 3} {I : Type u} [Fintype I]

omit [Fintype I] in
theorem BallMarking.isotopic_of_supportFamily [Finite I] (B B' : BallMarking M I)
    (J : I → ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞)
    (U : I → Set M.Carrier)
    (hJ : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × M.Carrier ↦ J i q.1 q.2))
    (hJi : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × M.Carrier ↦ (J i q.1).symm q.2))
    (hJ0 : ∀ i, J i 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hfix : ∀ i t x, x ∉ U i → J i t x = x ∧ (J i t).symm x = x)
    (hU : ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, (B.ball i).chart x ∉ U j)
    (hJ1 : ∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      J i 1 ((B.ball i).chart x) = (B'.ball i).chart x) :
    B.Isotopic B' := by
  have := Fintype.ofFinite I
  refine ⟨fun t ↦ Manifold.diffeomorphList J (Finset.univ : Finset I).toList (fun _ ↦ t),
    ThreeManifold.ConnectedSum.contMDiff_diffeomorphList_univ_diagonal J hJ,
    ThreeManifold.ConnectedSum.contMDiff_diffeomorphList_univ_diagonal_symm J hJi,
    ThreeManifold.ConnectedSum.diffeomorphList_univ_diagonal_zero J hJ0, ?_⟩
  intro i x hx
  have hmem : i ∈ (Finset.univ : Finset I).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
  have hy : ∀ j ∈ (Finset.univ : Finset I).toList, j ≠ i → (B.ball i).chart x ∉ U j :=
    fun j _ hji ↦ hU i j (Ne.symm hji) x hx
  rw [ThreeManifold.ConnectedSum.diffeomorphList_diagonal_one_apply_eq_of_disjoint_support J U hdisj hfix _
    (Finset.nodup_toList _) hmem hy]
  exact hJ1 i x hx

omit [Fintype I] in
theorem BallMarking.transport_of_supportDiffeomorphFamily [Finite I] (B B' : BallMarking M I)
    (F : I → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞) (U : I → Set M.Carrier)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hfix : ∀ i x, x ∉ U i → F i x = x ∧ (F i).symm x = x)
    (hU : ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, (B.ball i).chart x ∉ U j)
    (hF1 : ∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      F i ((B.ball i).chart x) = (B'.ball i).chart x) :
    B.Transport B' := by
  have := Fintype.ofFinite I
  refine ⟨Manifold.diffeomorphList (fun i _ ↦ F i) (Finset.univ : Finset I).toList
    (fun _ ↦ (1 : ℝ)), ?_⟩
  intro i x hx
  have hmem : i ∈ (Finset.univ : Finset I).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
  have hy : ∀ j ∈ (Finset.univ : Finset I).toList, j ≠ i → (B.ball i).chart x ∉ U j :=
    fun j _ hji ↦ hU i j (Ne.symm hji) x hx
  rw [ThreeManifold.ConnectedSum.diffeomorphList_diagonal_one_apply_eq_of_disjoint_support (fun i _ ↦ F i) U hdisj
    (fun i t x hx ↦ hfix i x hx) _ (Finset.nodup_toList _) hmem hy]
  exact hF1 i x hx

theorem connectedBallMarkingIsotopy_of_supportFamily
    (h : ∀ (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier] (I : Type u) [Fintype I]
      (B B' : BallMarking M I),
      ∃ (J : I → ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞)
        (U : I → Set M.Carrier),
        (∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × M.Carrier ↦ J i q.1 q.2)) ∧
        (∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × M.Carrier ↦ (J i q.1).symm q.2)) ∧
        (∀ i, J i 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞) ∧
        (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
        (∀ i t x, x ∉ U i → J i t x = x ∧ (J i t).symm x = x) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
          (B.ball i).chart x ∉ U j) ∧
        (∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
          J i 1 ((B.ball i).chart x) = (B'.ball i).chart x)) :
    connectedBallMarkingIsotopy.{u} := by
  intro M _ I _ B B'
  obtain ⟨J, U, hJ, hJi, hJ0, hdisj, hfix, hU, hJ1⟩ := h M I B B'
  exact B.isotopic_of_supportFamily B' J U hJ hJi hJ0 hdisj hfix hU hJ1

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u


variable {M : ClosedOrientedManifold.{u} 3}

theorem exists_supported_isotopy_of_transition_tube (c c' : OrientedBallChart M)
    (hover : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, c.chart x ∈ c'.chart.target)
    {V : Set ThreeManifold.ConnectedSum.E₃} (hVopen : IsOpen V) (hVsub : V ⊆ c'.chart.source)
    (hVψ : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, c'.chart.symm (c.chart x) ∈ V)
    (hVball : Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c'.chart.symm (c.chart (0 : ThreeManifold.ConnectedSum.E₃)) + t • (0 : ThreeManifold.ConnectedSum.E₃) ∈ V) :
    ∃ (J : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞) (K : Set ThreeManifold.ConnectedSum.E₃),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M.Carrier => J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × M.Carrier => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞ ∧
      IsCompact K ∧ K ⊆ V ∧
      (∀ t x, x ∉ c'.chart '' K → J t x = x ∧ (J t).symm x = x) ∧
      ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, J 1 (c.chart x) = c'.chart x := by
  have hover0 : c.chart (0 : ThreeManifold.ConnectedSum.E₃) ∈ c'.chart.target :=
    hover 0 (Metric.mem_closedBall_self (by norm_num))
  have hdetψ : 0 < (fderiv ℝ (fun x : ThreeManifold.ConnectedSum.E₃ => c'.chart.symm (c.chart x)) (0 : ThreeManifold.ConnectedSum.E₃)).det :=
    OrientedBallChart.det_fderiv_chartTransition_pos c c' hover0
  let Q : PartialDiffeomorph 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) ThreeManifold.ConnectedSum.E₃ ThreeManifold.ConnectedSum.E₃ ∞ := c.chart.trans c'.chart.symm
  let R : PartialDiffeomorph 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) ThreeManifold.ConnectedSum.E₃ ThreeManifold.ConnectedSum.E₃ ∞ :=
    (Diffeomorph.refl 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) ThreeManifold.ConnectedSum.E₃ ∞).toPartialDiffeomorph
  have hQfun : (Q : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) = fun x : ThreeManifold.ConnectedSum.E₃ => c'.chart.symm (c.chart x) := rfl
  have hRfun : (R : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) = id := rfl
  have hQsrc : Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ Q.source := by
    intro x hx
    change x ∈ c.chart.source ∩ c.chart ⁻¹' c'.chart.target
    exact ⟨c.closedBall_subset_source hx, hover x hx⟩
  have hRsrc : Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ R.source := by
    intro x _
    change x ∈ (Set.univ : Set ThreeManifold.ConnectedSum.E₃)
    exact Set.mem_univ x
  have hdetQ : 0 < (fderiv ℝ (Q : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) (0 : ThreeManifold.ConnectedSum.E₃)).det := by
    rwa [hQfun]
  have hdetR : (fderiv ℝ (R : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) (0 : ThreeManifold.ConnectedSum.E₃)).det = 1 := by
    rw [hRfun, fderiv_id]
    rw [show ContinuousLinearMap.det (ContinuousLinearMap.id ℝ ThreeManifold.ConnectedSum.E₃)
      = LinearMap.det (1 : ThreeManifold.ConnectedSum.E₃ →ₗ[ℝ] ThreeManifold.ConnectedSum.E₃) from rfl]
    exact map_one _
  obtain ⟨J, hJc, hJi, hJ0, hJ1, K, hKc, hKV, hKfix⟩ :=
    Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset
      (n := 3) Q R hQsrc hRsrc hVopen
      (by rintro y ⟨x, hx, rfl⟩; rw [hQfun]; exact hVψ x hx)
      (by rintro y ⟨x, hx, rfl⟩; rw [hRfun]; exact hVball hx)
      (by
        intro t ht
        rw [hQfun, hRfun]
        exact hseg t ht)
      (by rw [hdetR, mul_one]; exact hdetQ)
  obtain ⟨H, hHc, hHi, hHe, -, -, hHfix⟩ :=
    Manifold.exists_diffeomorph_extension_of_partial_chart_family (P := ℝ)
      c'.chart.symm.toOpenPartialHomeomorph c'.chart.contMDiffOn_invFun
      c'.chart.contMDiffOn_toFun J hJc hJi hKc (hKV.trans hVsub)
      (fun p z hz => hKfix p z hz)
  refine ⟨H, K, hHc, hHi, ?_, hKc, hKV, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro y
    rw [(hHe 0 y).1]
    by_cases hy : y ∈ c'.chart.symm.toOpenPartialHomeomorph.source
    · have h1 : Manifold.extendChartById c'.chart.symm.toOpenPartialHomeomorph (J 0) y
          = c'.chart.symm.toOpenPartialHomeomorph.symm
            (c'.chart.symm.toOpenPartialHomeomorph y) := by
        rw [Manifold.extendChartById, ite_eq_left hy, hJ0]
        rfl
      rw [h1, OpenPartialHomeomorph.left_inv _ hy]
      simp only [Diffeomorph.coe_refl, id_eq]
    · rw [Manifold.extendChartById, ite_eq_right hy]
      simp only [Diffeomorph.coe_refl, id_eq]
  · intro t y hy
    exact hHfix t y hy
  · intro x hx
    have h := hJ1 x hx
    rw [hQfun, hRfun] at h
    rw [(hHe 1 (c.chart x)).1,
      extendChartById_chartSymm_of_target c'.toBallChart (J 1) (hover x hx), h]
    rfl

theorem ballChartIsotopic_of_transition_tube (c c' : OrientedBallChart M)
    (hover : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, c.chart x ∈ c'.chart.target)
    {V : Set ThreeManifold.ConnectedSum.E₃} (hVopen : IsOpen V) (hVsub : V ⊆ c'.chart.source)
    (hVψ : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, c'.chart.symm (c.chart x) ∈ V)
    (hVball : Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c'.chart.symm (c.chart (0 : ThreeManifold.ConnectedSum.E₃)) + t • (0 : ThreeManifold.ConnectedSum.E₃) ∈ V) :
    Manifold.BallChartIsotopic c.toBallChart c'.toBallChart := by
  obtain ⟨J, -, hJc, hJi, hJ0, -, -, -, hJ1⟩ :=
    exists_supported_isotopy_of_transition_tube c c' hover hVopen hVsub hVψ hVball hseg
  exact ⟨J, hJc, hJi, hJ0, hJ1⟩

theorem ballChartIsotopic_of_center_eq (c c' : OrientedBallChart M)
    (hover : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, c.chart x ∈ c'.chart.target)
    (hc : c.chart (0 : ThreeManifold.ConnectedSum.E₃) = c'.chart (0 : ThreeManifold.ConnectedSum.E₃)) :
    Manifold.BallChartIsotopic c.toBallChart c'.toBallChart := by
  have h0' : (0 : ThreeManifold.ConnectedSum.E₃) ∈ c'.chart.source :=
    c'.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hψ0 : c'.chart.symm (c.chart (0 : ThreeManifold.ConnectedSum.E₃)) = (0 : ThreeManifold.ConnectedSum.E₃) := by
    rw [hc]
    exact c'.chart.left_inv h0'
  refine ballChartIsotopic_of_transition_tube c c' hover c'.chart.open_source
    (subset_refl _) (fun x hx => c'.chart.map_target (hover x hx))
    c'.closedBall_subset_source ?_
  intro t _
  rw [hψ0]
  simpa using c'.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))

theorem ballChartIsotopic_of_transition_segment_in_source (c c' : OrientedBallChart M)
    (hover : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, c.chart x ∈ c'.chart.target)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c'.chart.symm (c.chart (0 : ThreeManifold.ConnectedSum.E₃)) + t • (0 : ThreeManifold.ConnectedSum.E₃) ∈ c'.chart.source) :
    Manifold.BallChartIsotopic c.toBallChart c'.toBallChart :=
  ballChartIsotopic_of_transition_tube c c' hover c'.chart.open_source (subset_refl _)
    (fun x hx => c'.chart.map_target (hover x hx)) c'.closedBall_subset_source hseg

theorem affine_chart_source (c : OrientedBallChart M) (s : ThreeManifold.ConnectedSum.E₃) (r : ℝ)
    (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) :
    (c.affine s r hr hs).chart.source = {x : ThreeManifold.ConnectedSum.E₃ | s + r • x ∈ c.chart.source} := by
  ext x
  rw [show ((c.affine s r hr hs).chart.source)
      = (((DifferentialGeometry.Topology.Manifold.affineDiffeomorph s r (ne_of_gt hr)).toPartialDiffeomorph).toOpenPartialHomeomorph.trans
          c.chart.toOpenPartialHomeomorph).source from rfl]
  rw [OpenPartialHomeomorph.trans_source]
  change (x ∈ (Set.univ : Set ThreeManifold.ConnectedSum.E₃) ∧ s + r • x ∈ c.chart.source) ↔ s + r • x ∈ c.chart.source
  simp

private theorem smul_neg_inv_add_self (s : ThreeManifold.ConnectedSum.E₃) (r : ℝ) (hr : 0 < r) :
    s + r • (-(r⁻¹ • s)) = (0 : ThreeManifold.ConnectedSum.E₃) := by
  rw [smul_neg, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_neg_cancel]

theorem affine_chart_center_mem_target (c : OrientedBallChart M) (s : ThreeManifold.ConnectedSum.E₃) (r : ℝ)
    (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) :
    c.chart (0 : ThreeManifold.ConnectedSum.E₃) ∈ (c.affine s r hr hs).chart.target := by
  have h0src : (0 : ThreeManifold.ConnectedSum.E₃) ∈ c.chart.source :=
    c.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  refine ⟨c.chart.map_source h0src, ?_⟩
  change c.chart.symm (c.chart (0 : ThreeManifold.ConnectedSum.E₃))
    ∈ (DifferentialGeometry.Topology.Manifold.affineDiffeomorph s r (ne_of_gt hr)).toPartialDiffeomorph.target
  rw [show c.chart.symm (c.chart (0 : ThreeManifold.ConnectedSum.E₃)) = (0 : ThreeManifold.ConnectedSum.E₃) from c.chart.left_inv h0src]
  trivial

theorem affine_chart_zero_ne (c : OrientedBallChart M) (s : ThreeManifold.ConnectedSum.E₃) (r : ℝ)
    (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) (hs0 : s ≠ 0) :
    (c.affine s r hr hs).chart (0 : ThreeManifold.ConnectedSum.E₃) ≠ c.chart (0 : ThreeManifold.ConnectedSum.E₃) := by
  intro h
  rw [OrientedBallChart.affine_apply] at h
  simp only [smul_zero, add_zero] at h
  have hs2 : ‖s‖ ≤ 2 := by linarith [norm_nonneg s]
  have hs_src : s ∈ c.chart.source :=
    c.closedBall_subset_source (by rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]; exact hs2)
  have h0src : (0 : ThreeManifold.ConnectedSum.E₃) ∈ c.chart.source :=
    c.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  exact hs0 (c.chart.toPartialEquiv.injOn hs_src h0src h)

theorem det_fderiv_affine_chartTransition_pos (c : OrientedBallChart M) (s : ThreeManifold.ConnectedSum.E₃) (r : ℝ)
    (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) :
    0 < (fderiv ℝ (fun x : ThreeManifold.ConnectedSum.E₃ => (c.affine s r hr hs).chart.symm (c.chart x))
      (0 : ThreeManifold.ConnectedSum.E₃)).det :=
  OrientedBallChart.det_fderiv_chartTransition_pos c (c.affine s r hr hs)
    (affine_chart_center_mem_target c s r hr hs)

theorem ballChartIsotopic_affine (c : OrientedBallChart M) (s : ThreeManifold.ConnectedSum.E₃) (r : ℝ)
    (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) :
    Manifold.BallChartIsotopic c.toBallChart (c.affine s r hr hs).toBallChart := by
  set c' := c.affine s r hr hs with hc'def
  have hs2 : ‖s‖ ≤ 2 := by linarith [norm_nonneg s]
  have h0src : (0 : ThreeManifold.ConnectedSum.E₃) ∈ c.chart.source :=
    c.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hsrc : ∀ y : ThreeManifold.ConnectedSum.E₃, y ∈ c'.chart.source ↔ s + r • y ∈ c.chart.source := by
    intro y
    rw [hc'def, affine_chart_source c s r hr hs]
    exact Iff.rfl
  have hchart : ∀ y : ThreeManifold.ConnectedSum.E₃, c'.chart y = c.chart (s + r • y) :=
    fun y => OrientedBallChart.affine_apply c s r hr hs y
  have hneg : s + r • (-(r⁻¹ • s)) = (0 : ThreeManifold.ConnectedSum.E₃) := smul_neg_inv_add_self s r hr
  have halg : ∀ t : ℝ, s + r • ((1 - t) • (-(r⁻¹ • s))) = t • s := by
    intro t
    have h1 : r • ((1 - t) • (-(r⁻¹ • s))) = (-(1 - t)) • s := by
      rw [smul_neg, smul_smul, smul_neg, smul_smul,
        show r * ((1 - t) * r⁻¹) = 1 - t from by field_simp, neg_smul]
    rw [h1]
    have h2 : s + (-(1 - t)) • s = (1 + -(1 - t)) • s := by
      rw [add_smul, one_smul]
    rw [h2, show (1 : ℝ) + -(1 - t) = t from by ring]
  have hy : -(r⁻¹ • s) ∈ c'.chart.source := by
    rw [hsrc, hneg]
    exact h0src
  have hmap : c'.chart (-(r⁻¹ • s)) = c.chart (0 : ThreeManifold.ConnectedSum.E₃) := by rw [hchart, hneg]
  have hψ0 : c'.chart.symm (c.chart (0 : ThreeManifold.ConnectedSum.E₃)) = -(r⁻¹ • s) := by
    rw [← hmap]
    exact c'.chart.left_inv hy
  have hover : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, c.chart x ∈ c'.chart.target := by
    intro x hx
    refine ⟨c.chart.map_source (c.closedBall_subset_source hx), ?_⟩
    change c.chart.symm (c.chart x)
      ∈ (DifferentialGeometry.Topology.Manifold.affineDiffeomorph s r (ne_of_gt hr)).toPartialDiffeomorph.target
    rw [show c.chart.symm (c.chart x) = x from c.chart.left_inv (c.closedBall_subset_source hx)]
    trivial
  refine ballChartIsotopic_of_transition_segment_in_source c c' hover ?_
  intro t ht
  rw [hψ0]
  simp only [smul_zero, add_zero]
  rw [hsrc, halg]
  refine c.closedBall_subset_source ?_
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  nlinarith [ht.2, hs2, norm_nonneg s]

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u


variable {M : ClosedOrientedManifold.{u} 3} {I : Type u} [Fintype I]

omit [Fintype I] in
theorem BallMarking.disjoint_reserve_of_disjoint_support_regions {B B' : BallMarking M I}
    {V : I → Set M.Carrier} (hV : ∀ k, B.reserve k ∪ B'.reserve k ⊆ V k)
    (hdisj : ∀ k l, k ≠ l → Disjoint (V k) (V l)) {i j : I} (hij : i ≠ j) :
    Disjoint (B'.reserve i) (B.reserve j) :=
  (hdisj i j hij).mono (fun _ hy => hV i (subset_union_right hy))
    (fun _ hy => hV j (subset_union_left hy))

omit [Fintype I] in
theorem BallMarking.not_exists_disjoint_support_regions_of_not_disjoint {B B' : BallMarking M I}
    {i j : I} (hij : i ≠ j) (h : ¬ Disjoint (B'.reserve i) (B.reserve j)) :
    ¬ ∃ V : I → Set M.Carrier,
      (∀ k, B.reserve k ∪ B'.reserve k ⊆ V k) ∧
      (∀ k l, k ≠ l → Disjoint (V k) (V l)) := by
  rintro ⟨V, hV, hdisj⟩
  exact h (BallMarking.disjoint_reserve_of_disjoint_support_regions hV hdisj hij)

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u


namespace BallMarking

variable {M : ClosedOrientedManifold.{u} 3} {I : Type u} [Fintype I]

def relativeSupportRegion (B B' : BallMarking M I) (V : I → Set ThreeManifold.ConnectedSum.E₃) : Prop :=
  (∀ i, IsOpen (V i)) ∧
    (∀ i, V i ⊆ (B'.ball i).chart.source) ∧
    (∀ i, Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V i) ∧
    (∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      (B.ball i).chart x ∈ (B'.ball i).chart '' V i) ∧
    (∀ i j, i ≠ j → Disjoint ((B'.ball i).chart '' V i) ((B'.ball j).chart '' V j))

def straightLineTube (B B' : BallMarking M I) (V : I → Set ThreeManifold.ConnectedSum.E₃) : Prop :=
  ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (1 - t) • ((B'.ball i).chart.symm) ((B.ball i).chart (0 : ThreeManifold.ConnectedSum.E₃)) + t • (0 : ThreeManifold.ConnectedSum.E₃) ∈ V i

def orientationCompatible (B B' : BallMarking M I) : Prop :=
  ∀ i, 0 < (fderiv ℝ (fun x : ThreeManifold.ConnectedSum.E₃ => (B'.ball i).chart.symm ((B.ball i).chart x))
    (0 : ThreeManifold.ConnectedSum.E₃)).det

omit [Fintype I] in
theorem orientationCompatible_self (B : BallMarking M I) : orientationCompatible B B := by
  intro i
  have h0 : (0 : ThreeManifold.ConnectedSum.E₃) ∈ (B.ball i).chart.source :=
    (B.ball i).closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hev : (fun x : ThreeManifold.ConnectedSum.E₃ => (B.ball i).chart.symm ((B.ball i).chart x)) =ᶠ[𝓝 (0 : ThreeManifold.ConnectedSum.E₃)] id :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ThreeManifold.ConnectedSum.E₃) (by norm_num : (0 : ℝ) < 2))
      fun x hx => PartialDiffeomorph.symm_apply_apply (B.ball i).chart
        ((B.ball i).closedBall_subset_source hx)
  rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_id]
  rw [show (ContinuousLinearMap.id ℝ ThreeManifold.ConnectedSum.E₃).det = 1 from map_one _]
  norm_num

omit [Fintype I] in
theorem isotopic_of_relativeSupportRegion [Finite I] (B B' : BallMarking M I) {V : I → Set ThreeManifold.ConnectedSum.E₃}
    (hV : relativeSupportRegion B B' V) (htube : straightLineTube B B' V)
    (hori : orientationCompatible B B') : B.Isotopic B' := by
  classical
  obtain ⟨hopen, hVsrc, hballV, hsrcV, hdisjV⟩ := hV
  have hres_sub : ∀ i, (B.ball i).chart '' Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆
      (B'.ball i).chart '' V i := by
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hsrcV i x hx
  have hdata : ∀ i, ∃ (J : ℝ → Diffeomorph 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) ThreeManifold.ConnectedSum.E₃ ThreeManifold.ConnectedSum.E₃ ∞) (K : Set ThreeManifold.ConnectedSum.E₃),
      ContDiff ℝ ∞ (fun q : ℝ × ThreeManifold.ConnectedSum.E₃ => J q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ThreeManifold.ConnectedSum.E₃ => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) ThreeManifold.ConnectedSum.E₃ ∞ ∧
      IsCompact K ∧ K ⊆ V i ∧
      (∀ t y, y ∉ K → J t y = y ∧ (J t).symm y = y) ∧
      (∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
        J 1 ((B'.ball i).chart.symm ((B.ball i).chart x)) = x) := by
    intro i
    let φ₀ : PartialDiffeomorph 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) ThreeManifold.ConnectedSum.E₃ ThreeManifold.ConnectedSum.E₃ ∞ :=
      (B.ball i).chart.trans (B'.ball i).chart.symm
    let φ₁ : PartialDiffeomorph 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) ThreeManifold.ConnectedSum.E₃ ThreeManifold.ConnectedSum.E₃ ∞ :=
      (Diffeomorph.refl 𝓘(ℝ, ThreeManifold.ConnectedSum.E₃) ThreeManifold.ConnectedSum.E₃ ∞).toPartialDiffeomorph
    have hφ₀coe : (φ₀ : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) =
        fun x : ThreeManifold.ConnectedSum.E₃ => (B'.ball i).chart.symm ((B.ball i).chart x) := rfl
    have hφ₁coe : (φ₁ : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) = id := rfl
    have himg_sub : (B'.ball i).chart '' V i ⊆ (B'.ball i).chart.target := by
      rintro y ⟨z, hz, rfl⟩
      exact (B'.ball i).chart.map_source (hVsrc i hz)
    have h₀ : Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ φ₀.source := by
      intro x hx
      rw [PartialDiffeomorph.trans_source]
      refine ⟨(B.ball i).closedBall_subset_source hx, ?_⟩
      rw [PartialDiffeomorph.symm_source]
      exact himg_sub (hsrcV i x hx)
    have h₁ : Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ φ₁.source := fun x _ => mem_univ x
    have hV₀ : φ₀ '' Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V i := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hsrcV i x hx
      rw [show ((B.ball i).chart.trans (B'.ball i).chart.symm) x
          = (B'.ball i).chart.symm ((B.ball i).chart x) from rfl,
        show (B'.ball i).chart.symm ((B.ball i).chart x) = z from by
          rw [← hzy]
          exact PartialDiffeomorph.symm_apply_apply (B'.ball i).chart (hVsrc i hz)]
      exact hz
    have hV₁ : φ₁ '' Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V i := by
      rintro y ⟨x, hx, rfl⟩
      exact hballV i hx
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • φ₀ 0 + t • φ₁ 0 ∈ V i := by
      intro t ht
      have h0 : φ₀ 0 = (B'.ball i).chart.symm ((B.ball i).chart (0 : ThreeManifold.ConnectedSum.E₃)) := rfl
      have h1 : φ₁ 0 = (0 : ThreeManifold.ConnectedSum.E₃) := rfl
      rw [h0, h1]
      exact htube i t ht
    have hdet₁ : (fderiv ℝ (φ₁ : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) 0).det = 1 := by
      rw [hφ₁coe, fderiv_id]
      exact map_one _
    have hori' : 0 < (fderiv ℝ (φ₀ : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) 0).det *
        (fderiv ℝ (φ₁ : ThreeManifold.ConnectedSum.E₃ → ThreeManifold.ConnectedSum.E₃) 0).det := by
      rw [hdet₁, mul_one, hφ₀coe]
      exact hori i
    obtain ⟨J, hJc, hJi, hJ0, hJact, K, hKc, hKV, hKfix⟩ :=
      Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset
        φ₀ φ₁ h₀ h₁ (hopen i) hV₀ hV₁ hseg hori'
    exact ⟨J, K, hJc, hJi, hJ0, hKc, hKV, hKfix, hJact⟩
  have hman : ∀ i, ∃ (J' : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞)
      (U : Set M.Carrier),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M.Carrier => J' q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M.Carrier => (J' q.1).symm q.2) ∧
      J' 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞ ∧
      U ⊆ (B'.ball i).chart '' V i ∧
      (∀ t y, y ∉ U → J' t y = y ∧ (J' t).symm y = y) ∧
      (∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, J' 1 ((B.ball i).chart x) = (B'.ball i).chart x) := by
    intro i
    obtain ⟨J, K, hJc, hJi, hJ0, hKc, hKV, hKfix, hJact⟩ := hdata i
    have himg_sub : (B'.ball i).chart '' V i ⊆ (B'.ball i).chart.target := by
      rintro y ⟨z, hz, rfl⟩
      exact (B'.ball i).chart.map_source (hVsrc i hz)
    obtain ⟨J', hJ'c, hJ'i, hJ'form, -, -, hJ'fix⟩ :=
      Manifold.exists_diffeomorph_extension_of_partial_chart_family
        (P := ℝ) (B'.ball i).chart.symm.toOpenPartialHomeomorph
        (B'.ball i).chart.contMDiffOn_invFun (B'.ball i).chart.contMDiffOn_toFun
        J hJc hJi hKc (fun z hz => hVsrc i (hKV hz)) hKfix
    have hfix0 : J' 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞ := by
      apply Diffeomorph.ext
      intro y
      rw [(hJ'form 0 y).1, hJ0]
      by_cases hy : y ∈ (B'.ball i).chart.symm.toOpenPartialHomeomorph.source
      · rw [Manifold.extendChartById, ite_eq_left hy]
        exact (B'.ball i).chart.symm.toOpenPartialHomeomorph.left_inv hy
      · rw [Manifold.extendChartById, ite_eq_right hy]
        rfl
    have hsub : (B'.ball i).chart.symm.toOpenPartialHomeomorph.symm '' K ⊆
        (B'.ball i).chart '' V i := by
      rintro y ⟨k, hk, rfl⟩
      refine ⟨k, hKV hk, ?_⟩
      rfl
    have hfinal : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
        J' 1 ((B.ball i).chart x) = (B'.ball i).chart x := by
      intro x hx
      have hover : (B.ball i).chart x ∈ (B'.ball i).chart.target :=
        himg_sub (hsrcV i x hx)
      rw [(hJ'form 1 ((B.ball i).chart x)).1,
        extendChartById_chartSymm_of_target (B'.ball i).toBallChart (J 1) hover, hJact x hx]
    exact ⟨J', _, hJ'c, hJ'i, hfix0, hsub, hJ'fix, hfinal⟩
  choose J' U hJ'c hJ'i hJ'0 hUsub hJ'fix hJ'1 using hman
  refine B.isotopic_of_supportFamily B' J' U hJ'c hJ'i hJ'0 ?_ hJ'fix ?_ hJ'1
  · intro i j hij
    exact (hdisjV i j hij).mono (hUsub i) (hUsub j)
  · intro i j hij x hx hxu
    exact Set.disjoint_left.mp ((hdisjV i j hij).mono_left (hres_sub i))
      ⟨x, hx, rfl⟩ (hUsub j hxu)

omit [Fintype I] in
theorem disjoint_reserve_of_relativeSupportRegion (B B' : BallMarking M I) {V : I → Set ThreeManifold.ConnectedSum.E₃}
    (hV : relativeSupportRegion B B' V) {i j : I} (hij : i ≠ j) :
    Disjoint (B.reserve i) ((B'.ball j).chart '' V j) := by
  obtain ⟨-, -, -, hsrcV, hdisjV⟩ := hV
  refine (hdisjV i j hij).mono_left ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hsrcV i x hx

omit [Fintype I] in
theorem disjoint_reserve_of_relativeSupportRegion_self (B : BallMarking M I) {V : I → Set ThreeManifold.ConnectedSum.E₃}
    (hV : relativeSupportRegion B B V) {i j : I} (hij : i ≠ j) :
    Disjoint (B.reserve i) (B.reserve j) := by
  have hsrcV : ∀ k, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      (B.ball k).chart x ∈ (B.ball k).chart '' V k := fun k => hV.2.2.2.1 k
  refine (B.disjoint_reserve_of_relativeSupportRegion B hV hij).mono_right ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hsrcV j x hx

omit [Fintype I] in
theorem exists_relativeSupportRegion_self_of_subsingleton (B : BallMarking M I) [Subsingleton I] :
    ∃ V : I → Set ThreeManifold.ConnectedSum.E₃, relativeSupportRegion B B V ∧ straightLineTube B B V := by
  refine ⟨fun i => (B.ball i).chart.source, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i => (B.ball i).chart.open_source
  · exact fun _ => subset_rfl
  · exact fun i => (B.ball i).closedBall_subset_source
  · intro i x hx
    exact ⟨x, (B.ball i).closedBall_subset_source hx, rfl⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro i t ht
    have h0 : (0 : ThreeManifold.ConnectedSum.E₃) ∈ (B.ball i).chart.source :=
      (B.ball i).closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
    have hsymm : (B.ball i).chart.symm ((B.ball i).chart (0 : ThreeManifold.ConnectedSum.E₃)) = (0 : ThreeManifold.ConnectedSum.E₃) :=
      PartialDiffeomorph.symm_apply_apply (B.ball i).chart h0
    rw [hsymm]
    simpa using h0

omit [Fintype I] in
theorem isotopic_self_of_subsingleton (B : BallMarking M I) [Subsingleton I] : B.Isotopic B := by
  obtain ⟨V, hV, htube⟩ := B.exists_relativeSupportRegion_self_of_subsingleton
  exact B.isotopic_of_relativeSupportRegion B hV htube B.orientationCompatible_self

omit [Fintype I] in
theorem exists_relativeSupportRegion_of_disjoint_support_regions (B B' : BallMarking M I)
    (W : I → Set M.Carrier) (hopen : ∀ i, IsOpen (W i))
    (htarget : ∀ i, W i ⊆ (B'.ball i).chart.target)
    (hsrc : ∀ i, (B.ball i).chart '' Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ W i)
    (htgt : ∀ i, (B'.ball i).chart '' Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ W i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    ∃ V : I → Set ThreeManifold.ConnectedSum.E₃, relativeSupportRegion B B' V := by
  have himg : ∀ i, (B'.ball i).chart ''
      ((B'.ball i).chart.symm.toOpenPartialHomeomorph '' W i) = W i := by
    intro i
    ext y
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      rw [show (B'.ball i).chart
          ((B'.ball i).chart.symm.toOpenPartialHomeomorph w) = w from
        PartialDiffeomorph.apply_symm_apply (B'.ball i).chart (htarget i hw)]
      exact hw
    · intro hy
      exact ⟨(B'.ball i).chart.symm.toOpenPartialHomeomorph y, ⟨y, hy, rfl⟩,
        PartialDiffeomorph.apply_symm_apply (B'.ball i).chart (htarget i hy)⟩
  refine ⟨fun i => (B'.ball i).chart.symm.toOpenPartialHomeomorph '' W i,
    fun i => (B'.ball i).chart.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hopen i) (htarget i), ?_, ?_, ?_, ?_⟩
  · intro i y hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact (B'.ball i).chart.toPartialEquiv.map_target (htarget i hw)
  · intro i x hx
    exact ⟨(B'.ball i).chart x, htgt i ⟨x, hx, rfl⟩,
      PartialDiffeomorph.symm_apply_apply (B'.ball i).chart
        ((B'.ball i).closedBall_subset_source hx)⟩
  · intro i x hx
    rw [himg i]
    exact hsrc i ⟨x, hx, rfl⟩
  · intro i j hij
    rw [himg i, himg j]
    exact hdisj i j hij

omit [Fintype I] in
theorem exists_relativeSupportRegion_of_isEmpty (B B' : BallMarking M I) [IsEmpty I] :
    ∃ V : I → Set ThreeManifold.ConnectedSum.E₃, relativeSupportRegion B B' V ∧ straightLineTube B B' V := by
  refine ⟨fun i => (B'.ball i).chart.source, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i => (B'.ball i).chart.open_source
  · exact fun _ => subset_rfl
  · exact fun i => (B'.ball i).closedBall_subset_source
  · intro i
    exact isEmptyElim i
  · intro i
    exact isEmptyElim i
  · intro i
    exact isEmptyElim i

omit [Fintype I] in
theorem isotopic_of_isEmpty (B B' : BallMarking M I) [IsEmpty I] : B.Isotopic B' := by
  obtain ⟨V, hV, htube⟩ := B.exists_relativeSupportRegion_of_isEmpty B'
  exact B.isotopic_of_relativeSupportRegion B' hV htube fun i => isEmptyElim i

end BallMarking

private theorem preservesOrientation_of_eqOn_closedBall_chart
    {M : ConnectedClosedOrientedManifold.{u} 3}
    {c c' : OrientedBallChart M.toClosedOrientedManifold}
    (Φ : Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞)
    (hΦ : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      Φ (c.toBallChart.chart x) = c'.toBallChart.chart x) :
    Φ.preservesOrientation M.orientation M.orientation := by
  have h0c : (0 : ThreeManifold.ConnectedSum.E₃) ∈ c.toBallChart.chart.source :=
    c.toBallChart.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have h0c' : (0 : ThreeManifold.ConnectedSum.E₃) ∈ c'.toBallChart.chart.source :=
    c'.toBallChart.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hEq : (fun x : ThreeManifold.ConnectedSum.E₃ => Φ (c.toBallChart.chart x)) =ᶠ[𝓝 (0 : ThreeManifold.ConnectedSum.E₃)]
      (fun x : ThreeManifold.ConnectedSum.E₃ => c'.toBallChart.chart x) :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds (0 : ThreeManifold.ConnectedSum.E₃) (by norm_num)) hΦ
  have hchain : mfderiv (𝓡 3) (𝓡 3) (fun x : ThreeManifold.ConnectedSum.E₃ => Φ (c.toBallChart.chart x)) 0
      = mfderiv (𝓡 3) (𝓡 3) (⇑Φ) (c.toBallChart.chart 0)
        ∘L mfderiv (𝓡 3) (𝓡 3) (fun x : ThreeManifold.ConnectedSum.E₃ => c.toBallChart.chart x) 0 :=
    mfderiv_comp (x := (0 : ThreeManifold.ConnectedSum.E₃)) (f := fun x : ThreeManifold.ConnectedSum.E₃ => c.toBallChart.chart x) (g := ⇑Φ)
      (Φ.mdifferentiable (by simp) _)
      (PartialDiffeomorph.mdifferentiableAt c.toBallChart.chart (by simp) h0c)
  have hkey : mfderiv (𝓡 3) (𝓡 3) (⇑Φ) (c.toBallChart.chart 0)
      ∘L mfderiv (𝓡 3) (𝓡 3) (fun x : ThreeManifold.ConnectedSum.E₃ => c.toBallChart.chart x) 0
      = mfderiv (𝓡 3) (𝓡 3) (fun x : ThreeManifold.ConnectedSum.E₃ => c'.toBallChart.chart x) 0 := by
    rw [← hchain, Filter.EventuallyEq.mfderiv_eq hEq,
      hΦ 0 (Metric.mem_closedBall_self (by norm_num))]
    rfl
  have h3 : (ThreeManifold.ConnectedSum.chartTangentEquiv c h0c).toLinearEquiv.trans
      ((Φ.mfderivToContinuousLinearEquiv (by simp) (c.toBallChart.chart 0)).toLinearEquiv)
      = (ThreeManifold.ConnectedSum.chartTangentEquiv c' h0c').toLinearEquiv := by
    refine LinearEquiv.ext fun v => ?_
    simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact DFunLike.congr_fun hkey v
  refine Diffeomorph.preservesOrientation_of_eq_at Φ M.orientation M.orientation
    (c.toBallChart.chart 0) ?_
  rw [hΦ 0 (Metric.mem_closedBall_self (by norm_num))]
  erw [DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.orientation_eq_map_chartTangentEquiv c h0c,
    DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.orientation_map_map_trans
      (ThreeManifold.ConnectedSum.chartTangentEquiv c h0c).toLinearEquiv
      ((Φ.mfderivToContinuousLinearEquiv (by simp) (c.toBallChart.chart 0)).toLinearEquiv)
      (DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.stdOrientation 0),
    h3]
  exact (DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.orientation_eq_map_chartTangentEquiv c' h0c').symm

theorem selfTransport_of_connectedBallMarkingIsotopy (h : connectedBallMarkingIsotopy.{u}) :
    SelfTransport.{u} := by
  refine fun {M} c c' => ?_
  let B : BallMarking M.toClosedOrientedManifold (ULift.{u} PUnit) :=
    { ball := fun _ => c
      reserve_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij }
  let B' : BallMarking M.toClosedOrientedManifold (ULift.{u} PUnit) :=
    { ball := fun _ => c'
      reserve_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij }
  obtain ⟨Φ, hΦ⟩ := (h M.toClosedOrientedManifold (ULift.{u} PUnit) B B').toTransport
  exact ⟨Φ, preservesOrientation_of_eqOn_closedBall_chart Φ fun x hx => hΦ ⟨PUnit.unit⟩ x hx,
    fun x hx => hΦ ⟨PUnit.unit⟩ x hx⟩

theorem connectedBallMarkingIsotopy_of_relativeSupportRegion
    (h : ∀ (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier] (I : Type u) [Fintype I]
      (B B' : BallMarking M I),
      (∃ V : I → Set ThreeManifold.ConnectedSum.E₃, BallMarking.relativeSupportRegion B B' V ∧
        BallMarking.straightLineTube B B' V) ∧
      BallMarking.orientationCompatible B B') :
    connectedBallMarkingIsotopy.{u} := by
  intro M _ I _ B B'
  obtain ⟨⟨V, hV, htube⟩, hori⟩ := h M I B B'
  exact B.isotopic_of_relativeSupportRegion B' hV htube hori

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u


variable {M : ClosedOrientedManifold.{u} 3} {I : Type u} [Fintype I]

omit [Fintype I] in
theorem BallMarking.isotopic_of_relative_transition_tube [Finite I] (B B' : BallMarking M I)
    (hover : ∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      (B.ball i).chart x ∈ (B'.ball i).chart.target)
    (V : I → Set ThreeManifold.ConnectedSum.E₃) (hVopen : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (B'.ball i).chart.source)
    (hVψ : ∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      (B'.ball i).chart.symm ((B.ball i).chart x) ∈ V i)
    (hVball : ∀ i, Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V i)
    (hseg : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (B'.ball i).chart.symm ((B.ball i).chart 0) + t • (0 : ThreeManifold.ConnectedSum.E₃) ∈ V i)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint ((B'.ball i).chart '' V i) ((B'.ball j).chart '' V j))
    (havoid : ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      (B.ball i).chart x ∉ (B'.ball j).chart '' V j) :
    B.Isotopic B' := by
  have hdata : ∀ i, ∃ (J : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞)
      (K : Set ThreeManifold.ConnectedSum.E₃),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M.Carrier => J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × M.Carrier => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞ ∧
      IsCompact K ∧ K ⊆ V i ∧
      (∀ t x, x ∉ (B'.ball i).chart '' K → J t x = x ∧ (J t).symm x = x) ∧
      ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, J 1 ((B.ball i).chart x) = (B'.ball i).chart x :=
    fun i => exists_supported_isotopy_of_transition_tube (B.ball i) (B'.ball i) (hover i)
      (hVopen i) (hVsub i) (hVψ i) (hVball i) (hseg i)
  choose J K hJc hJi hJ0 hKc hKV hJfix hJ1 using hdata
  refine B.isotopic_of_supportFamily B' J (fun i => (B'.ball i).chart '' V i)
    hJc hJi hJ0 hdisj ?_ ?_ ?_
  · intro i t x hx
    exact hJfix i t x fun h => hx (Set.image_mono (hKV i) h)
  · intro i j hij x hx
    exact havoid i j hij x hx
  · intro i x hx
    exact hJ1 i x hx

theorem BallMarking.singleton_isotopic_of_affine (c : OrientedBallChart M) (s : ThreeManifold.ConnectedSum.E₃) (r : ℝ)
    (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) :
    (BallMarking.singleton c).Isotopic (BallMarking.singleton (c.affine s r hr hs)) :=
  BallMarking.isotopic_of_ballChartIsotopic _ _
    (i := PUnit.unit) (ballChartIsotopic_affine c s r hr hs)

omit [Fintype I] in
theorem BallMarking.isotopic_of_transition_tube [Subsingleton I] (B B' : BallMarking M I)
    (i : I)
    (hover : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, (B.ball i).chart x ∈ (B'.ball i).chart.target)
    {V : Set ThreeManifold.ConnectedSum.E₃} (hVopen : IsOpen V) (hVsub : V ⊆ (B'.ball i).chart.source)
    (hVψ : ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2, (B'.ball i).chart.symm ((B.ball i).chart x) ∈ V)
    (hVball : Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (B'.ball i).chart.symm ((B.ball i).chart 0) + t • (0 : ThreeManifold.ConnectedSum.E₃) ∈ V) :
    B.Isotopic B' :=
  BallMarking.isotopic_of_ballChartIsotopic B B' (i := i)
    (ballChartIsotopic_of_transition_tube (B.ball i) (B'.ball i) hover hVopen hVsub hVψ
      hVball hseg)

theorem connectedBallMarkingIsotopy_of_relative_transition_tube
    (h : ∀ (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier] (I : Type u)
      [Fintype I] (B B' : BallMarking M I),
      (∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
        (B.ball i).chart x ∈ (B'.ball i).chart.target) ∧
      ∃ V : I → Set ThreeManifold.ConnectedSum.E₃,
        (∀ i, IsOpen (V i)) ∧
        (∀ i, V i ⊆ (B'.ball i).chart.source) ∧
        (∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
          (B'.ball i).chart.symm ((B.ball i).chart x) ∈ V i) ∧
        (∀ i, Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V i) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) • (B'.ball i).chart.symm ((B.ball i).chart 0) + t • (0 : ThreeManifold.ConnectedSum.E₃) ∈ V i) ∧
        (∀ i j, i ≠ j →
          Disjoint ((B'.ball i).chart '' V i) ((B'.ball j).chart '' V j)) ∧
        ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
          (B.ball i).chart x ∉ (B'.ball j).chart '' V j) :
    connectedBallMarkingIsotopy.{u} := by
  intro M _ I _ B B'
  obtain ⟨hover, V, hVopen, hVsub, hVψ, hVball, hseg, hdisj, havoid⟩ := h M I B B'
  exact B.isotopic_of_relative_transition_tube B' hover V hVopen hVsub hVψ hVball hseg
    hdisj havoid

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u


namespace BallMarking

variable {M : ClosedOrientedManifold.{u} 3} {I : Type u} [Fintype I]

def RelativeTransitionTube (B B' : BallMarking M I) : Prop :=
  (∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
    (B.ball i).chart x ∈ (B'.ball i).chart.target) ∧
  ∃ V : I → Set ThreeManifold.ConnectedSum.E₃,
    (∀ i, IsOpen (V i)) ∧
    (∀ i, V i ⊆ (B'.ball i).chart.source) ∧
    (∀ i, ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      (B'.ball i).chart.symm ((B.ball i).chart x) ∈ V i) ∧
    (∀ i, Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2 ⊆ V i) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (B'.ball i).chart.symm ((B.ball i).chart 0) + t • (0 : ThreeManifold.ConnectedSum.E₃) ∈ V i) ∧
    (∀ i j, i ≠ j →
      Disjoint ((B'.ball i).chart '' V i) ((B'.ball j).chart '' V j)) ∧
    ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : ThreeManifold.ConnectedSum.E₃) 2,
      (B.ball i).chart x ∉ (B'.ball j).chart '' V j

omit [Fintype I] in
theorem isotropic_of_relativeTransitionTube [Finite I] (B B' : BallMarking M I)
    (h : B.RelativeTransitionTube B') : B.Isotopic B' := by
  obtain ⟨hover, V, hVopen, hVsub, hVψ, hVball, hseg, hdisj, havoid⟩ := h
  exact BallMarking.isotopic_of_relative_transition_tube B B' hover V hVopen hVsub
    hVψ hVball hseg hdisj havoid

omit [Fintype I] in
theorem relativeTransitionTube_refl_of_subsingleton (B : BallMarking M I) [Subsingleton I] :
    B.RelativeTransitionTube B := by
  exact ⟨fun i x hx => (B.ball i).chart.map_source ((B.ball i).closedBall_subset_source hx),
    fun i => (B.ball i).chart.source,
    fun i => (B.ball i).chart.open_source,
    fun _ => subset_rfl,
    fun i x hx => (B.ball i).chart.map_target ((B.ball i).chart.map_source
      ((B.ball i).closedBall_subset_source hx)),
    fun i => (B.ball i).closedBall_subset_source,
    fun i t ht => by
      have h0 : (0 : ThreeManifold.ConnectedSum.E₃) ∈ (B.ball i).chart.source :=
        (B.ball i).closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
      have hsymm : (B.ball i).chart.symm ((B.ball i).chart (0 : ThreeManifold.ConnectedSum.E₃)) = (0 : ThreeManifold.ConnectedSum.E₃) :=
        (B.ball i).chart.toPartialEquiv.left_inv' h0
      simpa only [hsymm, smul_zero, add_zero] using h0,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩

end BallMarking

theorem connectedBallMarkingIsotopy_of_relativeTransitionTube
    (h : ∀ (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier] (I : Type u)
      [Fintype I] (B B' : BallMarking M I), B.RelativeTransitionTube B') :
    connectedBallMarkingIsotopy.{u} := by
  intro M _ I _ B B'
  exact B.isotropic_of_relativeTransitionTube B' (h M I B B')

theorem selfTransport_of_relativeTransitionTube
    (h : ∀ (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier] (I : Type u)
      [Fintype I] (B B' : BallMarking M I), B.RelativeTransitionTube B') :
    SelfTransport.{u} :=
  selfTransport_of_connectedBallMarkingIsotopy
    (connectedBallMarkingIsotopy_of_relativeTransitionTube h)

end DifferentialGeometry.Topology

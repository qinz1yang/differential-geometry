module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import DifferentialGeometry.Topology.Manifold.Diffeomorph.Sigma
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Interior
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Locality
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Construction
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallMerge
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallSeam

@[expose] public section
section

section

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u v
abbrev SurvivingChartPreimages.E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)
  {L R : Type*}
  (e : L → OrientedBallChart M.toClosedOrientedManifold)
  (f : R → OrientedBallChart N.toClosedOrientedManifold)
  (b : L ⊕ R → OrientedBallChart
    (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (hbL : ∀ i x, x ∈ closedBall (0 : SurvivingChartPreimages.E3) 2 →
    ∃ hx : (e i).chart x ∉ c.chart '' ball (0 : SurvivingChartPreimages.E3) 1,
      (b (Sum.inl i)).chart x = inl c.toBallChart d.toBallChart a.1.toHomeomorph ⟨(e i).chart x, hx⟩)
  (hbR : ∀ i x, x ∈ closedBall (0 : SurvivingChartPreimages.E3) 2 →
    ∃ hx : (f i).chart x ∉ d.chart '' ball (0 : SurvivingChartPreimages.E3) 1,
      (b (Sum.inr i)).chart x = inr c.toBallChart d.toBallChart a.1.toHomeomorph ⟨(f i).chart x, hx⟩)

include hbL hbR in
theorem inl_mem_surviving_image_iff_of_avoids_boundary
    (hfd : ∀ i x, x ∈ closedBall (0 : SurvivingChartPreimages.E3) 2 →
      (f i).chart x ∉ d.chart '' closedBall (0 : SurvivingChartPreimages.E3) 1)
    (S : Set SurvivingChartPreimages.E3) (hS : S ⊆ closedBall (0 : SurvivingChartPreimages.E3) 2) (x : c.Punctured) :
    inl c.toBallChart d.toBallChart a.1.toHomeomorph x ∈ ⋃ i, (b i).chart '' S ↔
      x.val ∈ ⋃ i, (e i).chart '' S := by
  constructor
  · intro h
    obtain ⟨i,z,hz,hzx⟩ := mem_iUnion.mp h
    cases i with
    | inl i =>
      obtain ⟨hzi,ht⟩ := hbL i z (hS hz)
      rw [ht] at hzx
      exact mem_iUnion.mpr ⟨i,z,hz,congrArg Subtype.val
        (inl_injective c.toBallChart d.toBallChart a.1.toHomeomorph hzx)⟩
    | inr i =>
      obtain ⟨hzi,ht⟩ := hbR i z (hS hz)
      rw [ht] at hzx
      obtain ⟨w,_,hw⟩ := (inl_eq_inr_iff c.toBallChart d.toBallChart a.1.toHomeomorph _ _).mp hzx.symm
      exact False.elim (hfd i z (hS hz)
        ⟨a.1 w,sphere_subset_closedBall (a.1 w).property,congrArg Subtype.val hw⟩)
  · intro h
    obtain ⟨i,z,hz,hzx⟩ := mem_iUnion.mp h
    obtain ⟨hzi,ht⟩ := hbL i z (hS hz)
    exact mem_iUnion.mpr ⟨Sum.inl i,z,hz,ht.trans
      (congrArg (inl c.toBallChart d.toBallChart a.1.toHomeomorph) (Subtype.ext hzx))⟩

include hbL hbR in
theorem inr_mem_surviving_image_iff_of_avoids_boundary
    (hec : ∀ i x, x ∈ closedBall (0 : SurvivingChartPreimages.E3) 2 →
      (e i).chart x ∉ c.chart '' closedBall (0 : SurvivingChartPreimages.E3) 1)
    (S : Set SurvivingChartPreimages.E3) (hS : S ⊆ closedBall (0 : SurvivingChartPreimages.E3) 2) (x : d.Punctured) :
    inr c.toBallChart d.toBallChart a.1.toHomeomorph x ∈ ⋃ i, (b i).chart '' S ↔
      x.val ∈ ⋃ i, (f i).chart '' S := by
  constructor
  · intro h
    obtain ⟨i,z,hz,hzx⟩ := mem_iUnion.mp h
    cases i with
    | inr i =>
      obtain ⟨hzi,ht⟩ := hbR i z (hS hz)
      rw [ht] at hzx
      exact mem_iUnion.mpr ⟨i,z,hz,congrArg Subtype.val
        (inr_injective c.toBallChart d.toBallChart a.1.toHomeomorph hzx)⟩
    | inl i =>
      obtain ⟨hzi,ht⟩ := hbL i z (hS hz)
      rw [ht] at hzx
      obtain ⟨w,hw,_⟩ := (inl_eq_inr_iff c.toBallChart d.toBallChart a.1.toHomeomorph _ _).mp hzx
      exact False.elim (hec i z (hS hz)
        ⟨w,sphere_subset_closedBall w.property,congrArg Subtype.val hw⟩)
  · intro h
    obtain ⟨i,z,hz,hzx⟩ := mem_iUnion.mp h
    obtain ⟨hzi,ht⟩ := hbR i z (hS hz)
    exact mem_iUnion.mpr ⟨Sum.inr i,z,hz,ht.trans
      (congrArg (inr c.toBallChart d.toBallChart a.1.toHomeomorph) (Subtype.ext hzx))⟩

end DifferentialGeometry.Topology.ConnectedSumQuotient

end

end

section

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u v

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)
  {L R : Type*}
  (e : L → OrientedBallChart M.toClosedOrientedManifold)
  (f : R → OrientedBallChart N.toClosedOrientedManifold)
  (b : L ⊕ R → OrientedBallChart
    (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (hbL : ∀ i x, x ∈ closedBall (0 : SurvivingChartPreimages.E3) 2 →
    ∃ hx : (e i).chart x ∉ c.chart '' ball (0 : SurvivingChartPreimages.E3) 1,
      (b (Sum.inl i)).chart x = inl c.toBallChart d.toBallChart a.1.toHomeomorph ⟨(e i).chart x, hx⟩)
  (hbR : ∀ i x, x ∈ closedBall (0 : SurvivingChartPreimages.E3) 2 →
    ∃ hx : (f i).chart x ∉ d.chart '' ball (0 : SurvivingChartPreimages.E3) 1,
      (b (Sum.inr i)).chart x = inr c.toBallChart d.toBallChart a.1.toHomeomorph ⟨(f i).chart x, hx⟩)
  (hec : ∀ i, Disjoint ((e i).chart '' closedBall (0 : SurvivingChartPreimages.E3) 2) (c.chart '' closedBall (0 : SurvivingChartPreimages.E3) 2))
  (hfd : ∀ i, Disjoint ((f i).chart '' closedBall (0 : SurvivingChartPreimages.E3) 2) (d.chart '' closedBall (0 : SurvivingChartPreimages.E3) 2))

include hbL hbR hec hfd in
theorem collarMap_not_mem_surviving_closed_balls (p : CollarDomain) :
    collarMap c.toBallChart d.toBallChart a.1 p ∉ ⋃ i, (b i).chart '' closedBall (0 : SurvivingChartPreimages.E3) 1 := by
  have he (i : L) (x : SurvivingChartPreimages.E3) (hx : x ∈ closedBall (0 : SurvivingChartPreimages.E3) 2) :
      (e i).chart x ∉ c.chart '' closedBall (0 : SurvivingChartPreimages.E3) 1 :=
    fun h => disjoint_left.mp (hec i) ⟨x,hx,rfl⟩
      (image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num)) h)
  have hf (i : R) (x : SurvivingChartPreimages.E3) (hx : x ∈ closedBall (0 : SurvivingChartPreimages.E3) 2) :
      (f i).chart x ∉ d.chart '' closedBall (0 : SurvivingChartPreimages.E3) 1 :=
    fun h => disjoint_left.mp (hfd i) ⟨x,hx,rfl⟩
      (image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num)) h)
  by_cases ht : 0 ≤ (p.2 : ℝ)
  · rw [collarMap_of_nonneg _ _ _ p ht,
      inl_mem_surviving_image_iff_of_avoids_boundary c d a e f b hbL hbR hf _
        (_root_.Metric.closedBall_subset_closedBall (by norm_num))]
    intro h
    obtain ⟨i,z,hz,hzq⟩ := mem_iUnion.mp h
    apply disjoint_left.mp (hec i)
      ⟨z,_root_.Metric.closedBall_subset_closedBall (by norm_num) hz,hzq⟩
    refine ⟨(1 + (p.2 : ℝ)) • (p.1 : SurvivingChartPreimages.E3), ?_, rfl⟩
    rw [mem_closedBall,dist_zero_right,BallChart.norm_radial p.1 (by linarith)]
    exact (collar_left_radius p.2 ht).2.le.trans (by norm_num)
  · have htt := lt_of_not_ge ht
    rw [collarMap_of_neg _ _ _ p htt,
      inr_mem_surviving_image_iff_of_avoids_boundary c d a e f b hbL hbR he _
        (_root_.Metric.closedBall_subset_closedBall (by norm_num))]
    intro h
    obtain ⟨i,z,hz,hzq⟩ := mem_iUnion.mp h
    apply disjoint_left.mp (hfd i)
      ⟨z,_root_.Metric.closedBall_subset_closedBall (by norm_num) hz,hzq⟩
    refine ⟨(1 - (p.2 : ℝ)) • ((a.1 p.1) : SurvivingChartPreimages.E3), ?_, rfl⟩
    rw [mem_closedBall,dist_zero_right,BallChart.norm_radial (a.1 p.1) (by linarith)]
    exact (collar_right_radius p.2 htt.le).2.le.trans (by norm_num)

variable [Finite L] [Finite R]

include hbL hbR hec hfd in
theorem collarMap_mem_interior_surviving_complement (p : CollarDomain) :
    collarMap c.toBallChart d.toBallChart a.1 p ∈
      interior (⋃ i, (b i).chart '' ball (0 : SurvivingChartPreimages.E3) 1)ᶜ := by
  have hopen : IsOpen (⋃ i, (b i).chart '' closedBall (0 : SurvivingChartPreimages.E3) 1)ᶜ :=
    (isClosed_iUnion_of_finite (fun i => (b i).isCompact_closedBall_image.isClosed)).isOpen_compl
  apply mem_interior.mpr
  refine ⟨(⋃ i, (b i).chart '' closedBall (0 : SurvivingChartPreimages.E3) 1)ᶜ, ?_, hopen,
    collarMap_not_mem_surviving_closed_balls c d a e f b hbL hbR hec hfd p⟩
  intro x hx h
  obtain ⟨i,z,hz,hzx⟩ := mem_iUnion.mp h
  exact hx (mem_iUnion.mpr ⟨i,z,ball_subset_closedBall hz,hzx⟩)

end DifferentialGeometry.Topology.ConnectedSumQuotient

end

end
end

section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
abbrev PairedBallDistinctLocalMaps.E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2))
  (s : E) (a : BoundaryAttachment) (hends : endpoint s false ≠ endpoint s true)

abbrev PairedBallDistinctLocalMaps.connectedSumManifold := (smoothConnectedSum (N (endpoint s false)) (N (endpoint s true))
  (chart s false) (chart s true) a).toConnectedClosedOrientedManifold

variable (b : ThreeManifold.LFlag endpoint s ⊕ ThreeManifold.RFlag endpoint s → OrientedBallChart (PairedBallDistinctLocalMaps.connectedSumManifold N endpoint chart s a).toClosedOrientedManifold)
  (C : SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N (endpoint s false)).Carrier | (⟨endpoint s false, x⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallDistinctLocalMaps.E3) 1})
  (D : SmoothBoundaryAtlas (𝓡 3) 3 (⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ)

include hdisj in
theorem isLocalDiffeomorphAt_core_left
    (hbL : ∀ p x, x ∈ closedBall (0 : PairedBallDistinctLocalMaps.E3) 2 →
      ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x ∉
          (chart s false).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1,
        (b (Sum.inl p)).chart x = ConnectedSumQuotient.inl (chart s false).toBallChart
          (chart s true).toBallChart a.1.toHomeomorph
          ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x, hx⟩)
    (hbR : ∀ p x, x ∈ closedBall (0 : PairedBallDistinctLocalMaps.E3) 2 →
      ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x ∉
          (chart s true).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1,
        (b (Sum.inr p)).chart x = ConnectedSumQuotient.inr (chart s false).toBallChart
          (chart s true).toBallChart a.1.toHomeomorph
          ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x, hx⟩)
    (F : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false) →
      ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ))
    (hF : ∀ x, (F x).val = ConnectedSumQuotient.inl (chart s false).toBallChart
      (chart s true).toBallChart a.1.toHomeomorph
      (selectedPuncturedFactorHomeomorph N endpoint chart s false hends x).val)
    (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false))
    (hx : x.val ∉ (chart s false).chart '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 1) :
    let _ : ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false)) := C.toChartedSpace
    let _ := D.toChartedSpace
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F x := by
  let _ : ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false)) := C.toChartedSpace
  let _ := D.toChartedSpace
  let U := (chart s false).toBallChart.interior
  let g : U → (PairedBallDistinctLocalMaps.connectedSumManifold N endpoint chart s a).Carrier := ConnectedSumQuotient.interiorLeft (chart s false).toBallChart (chart s true).toBallChart a.1
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g :=
    (smoothConnectedSum (N (endpoint s false)) (N (endpoint s true))
      (chart s false) (chart s true) a).interiorLeft_localDiffeomorph
  apply C.isLocalDiffeomorphAt_of_open_ambient_map D U g hg _ F _ x hx
  · intro y
    have hn : y.val ∉ (chart s false).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1 :=
      fun h => y.property (Set.image_mono ball_subset_closedBall h)
    have hsrc : (⟨endpoint s false, y.val⟩ : Σ v, (N v).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallDistinctLocalMaps.E3) 1 ↔
        y.val ∉ ⋃ p, (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart ''
          ball (0 : PairedBallDistinctLocalMaps.E3) 1 := by
      rw [selected_holes_iff N endpoint chart s false hends]
      simp only [hn, false_or]
    have ht := ConnectedSumQuotient.inl_mem_surviving_image_iff_of_avoids_boundary
      (chart s false) (chart s true) a
      (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false))
      (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true)) b hbL hbR
      (remainingIncidenceChart_avoids_selected N endpoint chart s true hdisj)
      (ball (0 : PairedBallDistinctLocalMaps.E3) 1)
      (ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num)))
      ((chart s false).toBallChart.interiorToPunctured y)
    exact hsrc.trans (not_congr ht).symm
  · intro y hy
    exact hF y

end DifferentialGeometry.Topology.ThreeManifold

end

end

section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w

variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2))
  (s : E) (a : BoundaryAttachment) (hends : endpoint s false ≠ endpoint s true)

variable (b : ThreeManifold.LFlag endpoint s ⊕ ThreeManifold.RFlag endpoint s → OrientedBallChart (PairedBallDistinctLocalMaps.connectedSumManifold N endpoint chart s a).toClosedOrientedManifold)
  (C : SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N (endpoint s true)).Carrier | (⟨endpoint s true, x⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallDistinctLocalMaps.E3) 1})
  (D : SmoothBoundaryAtlas (𝓡 3) 3 (⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ)

include hdisj in
theorem isLocalDiffeomorphAt_core_right
    (hbL : ∀ p x, x ∈ closedBall (0 : PairedBallDistinctLocalMaps.E3) 2 →
      ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x ∉
          (chart s false).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1,
        (b (Sum.inl p)).chart x = ConnectedSumQuotient.inl (chart s false).toBallChart
          (chart s true).toBallChart a.1.toHomeomorph
          ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x, hx⟩)
    (hbR : ∀ p x, x ∈ closedBall (0 : PairedBallDistinctLocalMaps.E3) 2 →
      ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x ∉
          (chart s true).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1,
        (b (Sum.inr p)).chart x = ConnectedSumQuotient.inr (chart s false).toBallChart
          (chart s true).toBallChart a.1.toHomeomorph
          ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x, hx⟩)
    (F : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true) →
      ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ))
    (hF : ∀ x, (F x).val = ConnectedSumQuotient.inr (chart s false).toBallChart
      (chart s true).toBallChart a.1.toHomeomorph
      (selectedPuncturedFactorHomeomorph N endpoint chart s true hends x).val)
    (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true))
    (hx : x.val ∉ (chart s true).chart '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 1) :
    let _ : ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true)) := C.toChartedSpace
    let _ := D.toChartedSpace
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ F x := by
  let _ : ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true)) := C.toChartedSpace
  let _ := D.toChartedSpace
  let U := (chart s true).toBallChart.interior
  let g : U → (PairedBallDistinctLocalMaps.connectedSumManifold N endpoint chart s a).Carrier := ConnectedSumQuotient.interiorRight (chart s false).toBallChart (chart s true).toBallChart a.1
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g :=
    (smoothConnectedSum (N (endpoint s false)) (N (endpoint s true))
      (chart s false) (chart s true) a).interiorRight_localDiffeomorph
  apply C.isLocalDiffeomorphAt_of_open_ambient_map D U g hg _ F _ x hx
  · intro y
    have hn : y.val ∉ (chart s true).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1 :=
      fun h => y.property (Set.image_mono ball_subset_closedBall h)
    have hsrc : (⟨endpoint s true, y.val⟩ : Σ v, (N v).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallDistinctLocalMaps.E3) 1 ↔
        y.val ∉ ⋃ p, (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart ''
          ball (0 : PairedBallDistinctLocalMaps.E3) 1 := by
      rw [selected_holes_iff N endpoint chart s true hends]
      simp only [hn, false_or]
    have ht := ConnectedSumQuotient.inr_mem_surviving_image_iff_of_avoids_boundary
      (chart s false) (chart s true) a
      (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false))
      (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true)) b hbL hbR
      (remainingIncidenceChart_avoids_selected N endpoint chart s false hdisj)
      (ball (0 : PairedBallDistinctLocalMaps.E3) 1)
      (ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num)))
      ((chart s true).toBallChart.interiorToPunctured y)
    exact hsrc.trans (not_congr ht).symm
  · intro y hy
    exact hF y

end DifferentialGeometry.Topology.ThreeManifold

end

end

section

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w

variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2))
  (s : E) (a : BoundaryAttachment) (hends : endpoint s false ≠ endpoint s true)

variable (b : ThreeManifold.LFlag endpoint s ⊕ ThreeManifold.RFlag endpoint s → OrientedBallChart (PairedBallDistinctLocalMaps.connectedSumManifold N endpoint chart s a).toClosedOrientedManifold)
  {Z : Type*}
  (H : Quot (seamRel N endpoint chart hdisj s a) →
    ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ) ⊕ Z)
  (hL : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
      y.val = ConnectedSumQuotient.inl (chart s false).toBallChart (chart s true).toBallChart
        a.1.toHomeomorph (selectedPuncturedFactorHomeomorph N endpoint chart s false hends x).val)

def leftFactorMap (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false)) :
    ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ) := (hL x).choose

theorem leftFactorMap_rep (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false)) :
    H (Quot.mk _ ⟨endpoint s false, x⟩) =
      Sum.inl (leftFactorMap N endpoint chart hdisj s a hends b H hL x) := (hL x).choose_spec.1

theorem leftFactorMap_val (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false)) :
    (leftFactorMap N endpoint chart hdisj s a hends b H hL x).val =
      ConnectedSumQuotient.inl (chart s false).toBallChart (chart s true).toBallChart
        a.1.toHomeomorph (selectedPuncturedFactorHomeomorph N endpoint chart s false hends x).val :=
  (hL x).choose_spec.2

variable (hR : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true),
    ∃ y, H (Quot.mk _ ⟨endpoint s true, x⟩) = Sum.inl y ∧
      y.val = ConnectedSumQuotient.inr (chart s false).toBallChart (chart s true).toBallChart
        a.1.toHomeomorph (selectedPuncturedFactorHomeomorph N endpoint chart s true hends x).val)

def rightFactorMap (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true)) :
    ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ) := (hR x).choose

theorem rightFactorMap_rep (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true)) :
    H (Quot.mk _ ⟨endpoint s true, x⟩) =
      Sum.inl (rightFactorMap N endpoint chart hdisj s a hends b H hR x) := (hR x).choose_spec.1

theorem rightFactorMap_val (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true)) :
    (rightFactorMap N endpoint chart hdisj s a hends b H hR x).val =
      ConnectedSumQuotient.inr (chart s false).toBallChart (chart s true).toBallChart
        a.1.toHomeomorph (selectedPuncturedFactorHomeomorph N endpoint chart s true hends x).val :=
  (hR x).choose_spec.2

end DifferentialGeometry.Topology.ThreeManifold

end

end

section

noncomputable section

open Set Metric Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
abbrev PairedBallDistinctLocalMaps.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

private def seamDomainDiffeomorph :
    SelfAttachment.directSeamDomain ≃ₘ⟮PairedBallDistinctLocalMaps.CollarModel, PairedBallDistinctLocalMaps.CollarModel⟯ ConnectedSumQuotient.CollarDomain where
  toFun p := (p.val.1, ⟨p.val.2,p.property.2⟩)
  invFun p := ⟨(p.1,p.2.val),trivial,p.2.property⟩
  left_inv p := rfl
  right_inv p := rfl
  contMDiff_toFun := by
    apply ContMDiff.prodMk (contMDiff_fst.comp contMDiff_subtype_val)
    apply (ContMDiff.subtypeVal_comp_iff ConnectedSumQuotient.collarInterval _).mp
    exact contMDiff_snd.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff SelfAttachment.directSeamDomain _).mp
    exact contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)

variable {V : Type v} {E : Type w} [Finite E]
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2))
  (s : E) (a : BoundaryAttachment) (hends : endpoint s false ≠ endpoint s true)

variable (b : ThreeManifold.LFlag endpoint s ⊕ ThreeManifold.RFlag endpoint s → OrientedBallChart (PairedBallDistinctLocalMaps.connectedSumManifold N endpoint chart s a).toClosedOrientedManifold)
  (D : SmoothBoundaryAtlas (𝓡 3) 3 (⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 3) Z]
  [IsManifold (𝓡∂ 3) ∞ Z]
  (H : Quot (seamRel N endpoint chart hdisj s a) →
    ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ) ⊕ Z)
  (hL : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
      y.val = ConnectedSumQuotient.inl (chart s false).toBallChart (chart s true).toBallChart
        a.1.toHomeomorph (selectedPuncturedFactorHomeomorph N endpoint chart s false hends x).val)
  (hR : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true),
    ∃ y, H (Quot.mk _ ⟨endpoint s true, x⟩) = Sum.inl y ∧
      y.val = ConnectedSumQuotient.inr (chart s false).toBallChart (chart s true).toBallChart
        a.1.toHomeomorph (selectedPuncturedFactorHomeomorph N endpoint chart s true hends x).val)

private def seamImage (p : SelfAttachment.directSeamDomain) :
    ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ) :=
  if ht : 0 ≤ p.val.2 then
    leftFactorMap N endpoint chart hdisj s a hends b H hL
      (radialPoint N endpoint chart hdisj s false p.val.1 (1 + p.val.2)
        ⟨by linarith,by linarith [p.property.2.2]⟩)
  else
    rightFactorMap N endpoint chart hdisj s a hends b H hR
      (radialPoint N endpoint chart hdisj s true (a.1 p.val.1) (1 - p.val.2)
        ⟨by linarith,by linarith [p.property.2.1]⟩)

omit [Finite E] [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 3) Z]
  [IsManifold (𝓡∂ 3) ∞ Z] in
private theorem seamImage_val (p : SelfAttachment.directSeamDomain) :
    (seamImage N endpoint chart hdisj s a hends b H hL hR p).val =
      ConnectedSumQuotient.collarMap (chart s false).toBallChart (chart s true).toBallChart a.1
        (seamDomainDiffeomorph p) := by
  have hleft : (seamDomainDiffeomorph p).1 = p.val.1 := rfl
  have hright : ((seamDomainDiffeomorph p).2 : ℝ) = p.val.2 := rfl
  by_cases ht : 0 ≤ p.val.2
  · rw [show seamImage N endpoint chart hdisj s a hends b H hL hR p =
        leftFactorMap N endpoint chart hdisj s a hends b H hL
          (radialPoint N endpoint chart hdisj s false p.val.1 (1 + p.val.2)
            ⟨by linarith,by linarith [p.property.2.2]⟩) from dite_eq_left ht]
    rw [leftFactorMap_val,ConnectedSumQuotient.collarMap_of_nonneg _ _ _ _ (by simpa only [hright] using ht)]
    congr 1
  · rw [show seamImage N endpoint chart hdisj s a hends b H hL hR p =
        rightFactorMap N endpoint chart hdisj s a hends b H hR
          (radialPoint N endpoint chart hdisj s true (a.1 p.val.1) (1 - p.val.2)
            ⟨by linarith,by linarith [p.property.2.1]⟩) from dite_eq_right ht]
    rw [rightFactorMap_val,ConnectedSumQuotient.collarMap_of_neg _ _ _ _
      (by simpa only [hright] using lt_of_not_ge ht)]
    congr 1

omit [Finite E] [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 3) Z]
  [IsManifold (𝓡∂ 3) ∞ Z] in
private theorem seamChart_comp_eq :
    H ∘ seamChart N endpoint chart hdisj s a =
      Sum.inl ∘ seamImage N endpoint chart hdisj s a hends b H hL hR := by
  funext p
  simp only [Function.comp_apply,seamChart,seamImage]
  split_ifs with ht
  · exact leftFactorMap_rep N endpoint chart hdisj s a hends b H hL _
  · exact rightFactorMap_rep N endpoint chart hdisj s a hends b H hR _

include hdisj hends hL hR in
theorem isLocalDiffeomorph_seam_comp_of_factor_representatives
    (hbL : ∀ p x, x ∈ closedBall (0 : PairedBallDistinctLocalMaps.E3) 2 →
      ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x ∉
          (chart s false).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1,
        (b (Sum.inl p)).chart x = ConnectedSumQuotient.inl (chart s false).toBallChart
          (chart s true).toBallChart a.1.toHomeomorph
          ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x, hx⟩)
    (hbR : ∀ p x, x ∈ closedBall (0 : PairedBallDistinctLocalMaps.E3) 2 →
      ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x ∉
          (chart s true).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1,
        (b (Sum.inr p)).chart x = ConnectedSumQuotient.inr (chart s false).toBallChart
          (chart s true).toBallChart a.1.toHomeomorph
          ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x, hx⟩) :
    let _ := D.toChartedSpace
    IsLocalDiffeomorph PairedBallDistinctLocalMaps.CollarModel (𝓡∂ 3) ∞ (H ∘ seamChart N endpoint chart hdisj s a) := by
  let _ := D.toChartedSpace
  let _ := D.isManifold
  rw [seamChart_comp_eq N endpoint chart hdisj s a hends b H hL hR]
  apply DifferentialGeometry.isLocalDiffeomorph_comp isLocalDiffeomorph_sum_inl
  intro p
  apply D.isLocalDiffeomorphAt_of_subtype_val
  · rw [seamImage_val]
    have hsep (side : Bool) : ∀ q : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s side},
        Disjoint ((PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s side) q).chart '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2)
          ((chart s side).chart '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2) := by
      intro q
      rw [disjoint_left]
      rintro x ⟨y,hy,hyx⟩ ⟨z,hz,hzx⟩
      apply disjoint_left.mp (hdisj (show q.val ≠ (s, side) from
        fun h => q.property.1 (congrArg Prod.fst h)))
        (⟨y,hy,rfl⟩ : PairedBallGluing.flagMap N endpoint chart q.val y ∈ PairedBallGluing.flagMap N endpoint chart q.val '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2)
      refine ⟨z,hz,?_⟩
      rw [← remainingIncidenceChart_sigma_apply N endpoint chart s (endpoint s side) q,hyx]
      exact congrArg (Sigma.mk (endpoint s side)) hzx
    exact ConnectedSumQuotient.collarMap_mem_interior_surviving_complement
      (chart s false) (chart s true) a
      (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false))
      (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true)) b hbL hbR
      (hsep false) (hsep true) _
  · have heq : (Subtype.val ∘ seamImage N endpoint chart hdisj s a hends b H hL hR) =
        ConnectedSumQuotient.collarMap (chart s false).toBallChart (chart s true).toBallChart a.1 ∘
          seamDomainDiffeomorph := funext (seamImage_val N endpoint chart hdisj s a hends b H hL hR)
    rw [heq]
    exact (seamDomainDiffeomorph.isLocalDiffeomorph p).comp (𝓡 3) _
      ((smoothConnectedSum (N (endpoint s false)) (N (endpoint s true))
        (chart s false) (chart s true) a).collar_localDiffeomorph _)

end DifferentialGeometry.Topology.ThreeManifold

end

end

section

noncomputable section

open Set Metric Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w

variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 2))
  (s : E) (a : BoundaryAttachment) (hends : endpoint s false ≠ endpoint s true)

variable (b : ThreeManifold.LFlag endpoint s ⊕ ThreeManifold.RFlag endpoint s → OrientedBallChart (PairedBallDistinctLocalMaps.connectedSumManifold N endpoint chart s a).toClosedOrientedManifold)
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallDistinctLocalMaps.E3) 1})
  (D : SmoothBoundaryAtlas (𝓡 3) 3 (⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ)
  (H : Quot (seamRel N endpoint chart hdisj s a) →
    ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ) ⊕
      (Σ v : PairedBallMerge.RemainingVertex endpoint s, PairedBallGluing.PuncturedFactor N endpoint chart v.val))
  (hL : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
      y.val = ConnectedSumQuotient.inl (chart s false).toBallChart (chart s true).toBallChart
        a.1.toHomeomorph (selectedPuncturedFactorHomeomorph N endpoint chart s false hends x).val)
  (hR : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s true),
    ∃ y, H (Quot.mk _ ⟨endpoint s true, x⟩) = Sum.inl y ∧
      y.val = ConnectedSumQuotient.inr (chart s false).toBallChart (chart s true).toBallChart
        a.1.toHomeomorph (selectedPuncturedFactorHomeomorph N endpoint chart s true hends x).val)
  (hu : ∀ (v : PairedBallMerge.RemainingVertex endpoint s) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
    H (Quot.mk _ ⟨v.val, x⟩) = Sum.inr ⟨v, x⟩)

include hdisj hends hL hR hu in
theorem isLocalDiffeomorph_core_comp_of_factor_representatives
    (hbL : ∀ p x, x ∈ closedBall (0 : PairedBallDistinctLocalMaps.E3) 2 →
      ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x ∉
          (chart s false).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1,
        (b (Sum.inl p)).chart x = ConnectedSumQuotient.inl (chart s false).toBallChart
          (chart s true).toBallChart a.1.toHomeomorph
          ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x, hx⟩)
    (hbR : ∀ p x, x ∈ closedBall (0 : PairedBallDistinctLocalMaps.E3) 2 →
      ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x ∉
          (chart s true).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1,
        (b (Sum.inr p)).chart x = ConnectedSumQuotient.inr (chart s false).toBallChart
          (chart s true).toBallChart a.1.toHomeomorph
          ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x, hx⟩) :
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) :=
      fun v => (C v).toChartedSpace
    let _ := D.toChartedSpace
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (H ∘ seamCoreInclusion N endpoint chart hdisj s a) := by
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) :=
    fun v => (C v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞ (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  let Q := Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v
  let O := seamCore N endpoint chart hdisj s
  let G := H ∘ seamCoreInclusion N endpoint chart hdisj s a
  intro x
  obtain ⟨⟨v,y⟩,hx⟩ := x
  let U : TopologicalSpace.Opens (PairedBallGluing.PuncturedFactor N endpoint chart v) :=
    ⟨(Sigma.mk v) ⁻¹' O, O.isOpen.preimage continuous_sigmaMk⟩
  let lift : U → O := fun z => ⟨⟨v,z.val⟩,z.property⟩
  let yU : U := ⟨y,hx⟩
  have hlift : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ lift := by
    intro z
    apply DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
      (V := O) (f := fun z : U => (⟨v,z.val⟩ : Q))
      (fun z : U => z.property)
    exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val U z).comp (𝓡∂ 3) Q
      (isLocalDiffeomorph_sigmaMk (I := 𝓡∂ 3) (M := PairedBallGluing.PuncturedFactor N endpoint chart) v z.val)
  apply DifferentialGeometry.isLocalDiffeomorphAt_of_comp (f := lift) (g := G) (x := yU) _ (hlift yU)
  by_cases hv : v = endpoint s false
  · subst v
    have havoid : y.val ∉ (chart s false).chart '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 1 := by
      intro hy
      apply (mem_seamCore_iff N endpoint chart hdisj s ⟨endpoint s false,y⟩).mp hx
      exact Or.inl (by rcases hy with ⟨z,hz,hzy⟩; exact ⟨z,hz,congrArg (Sigma.mk _) hzy⟩)
    let F := leftFactorMap N endpoint chart hdisj s a hends b H hL
    have hF := isLocalDiffeomorphAt_core_left N endpoint chart hdisj s a hends b
      (C (endpoint s false)) D hbL hbR F
      (leftFactorMap_val N endpoint chart hdisj s a hends b H hL) y havoid
    have hcomp := (DifferentialGeometry.isLocalDiffeomorph_subtype_val U yU).comp
      (𝓡∂ 3) _ hF
    have hsum := hcomp.comp (𝓡∂ 3) _ (isLocalDiffeomorph_sum_inl (I := 𝓡∂ 3)
      (N := Σ v : PairedBallMerge.RemainingVertex endpoint s, PairedBallGluing.PuncturedFactor N endpoint chart v.val) (F y))
    have heq : G ∘ lift = Sum.inl ∘ F ∘ (Subtype.val : U → _) := by
      funext z
      exact leftFactorMap_rep N endpoint chart hdisj s a hends b H hL z.val
    simpa only [heq] using hsum
  · by_cases hv' : v = endpoint s true
    · subst v
      have havoid : y.val ∉ (chart s true).chart '' closedBall (0 : PairedBallDistinctLocalMaps.E3) 1 := by
        intro hy
        apply (mem_seamCore_iff N endpoint chart hdisj s ⟨endpoint s true,y⟩).mp hx
        exact Or.inr (by rcases hy with ⟨z,hz,hzy⟩; exact ⟨z,hz,congrArg (Sigma.mk _) hzy⟩)
      let F := rightFactorMap N endpoint chart hdisj s a hends b H hR
      have hF := isLocalDiffeomorphAt_core_right N endpoint chart hdisj s a hends b
        (C (endpoint s true)) D hbL hbR F
        (rightFactorMap_val N endpoint chart hdisj s a hends b H hR) y havoid
      have hcomp := (DifferentialGeometry.isLocalDiffeomorph_subtype_val U yU).comp
        (𝓡∂ 3) _ hF
      have hsum := hcomp.comp (𝓡∂ 3) _ (isLocalDiffeomorph_sum_inl (I := 𝓡∂ 3)
        (N := Σ v : PairedBallMerge.RemainingVertex endpoint s, PairedBallGluing.PuncturedFactor N endpoint chart v.val) (F y))
      have heq : G ∘ lift = Sum.inl ∘ F ∘ (Subtype.val : U → _) := by
        funext z
        exact rightFactorMap_rep N endpoint chart hdisj s a hends b H hR z.val
      simpa only [heq] using hsum
    · let vr : PairedBallMerge.RemainingVertex endpoint s := ⟨v,hv,hv'⟩
      have hcomp := (DifferentialGeometry.isLocalDiffeomorph_subtype_val U yU).comp (𝓡∂ 3) _
        (isLocalDiffeomorph_sigmaMk (I := 𝓡∂ 3)
          (M := fun v : PairedBallMerge.RemainingVertex endpoint s => PairedBallGluing.PuncturedFactor N endpoint chart v.val) vr y)
      have hsum := hcomp.comp (𝓡∂ 3) _ (isLocalDiffeomorph_sum_inr (I := 𝓡∂ 3)
        (M := Σ v : PairedBallMerge.RemainingVertex endpoint s, PairedBallGluing.PuncturedFactor N endpoint chart v.val)
        (N := ↥((⋃ p, (b p).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1)ᶜ)) ⟨vr,y⟩)
      have heq : G ∘ lift = Sum.inr ∘ Sigma.mk vr ∘ (Subtype.val : U → _) := by
        funext z
        exact hu vr z.val
      simpa only [heq] using hsum

end DifferentialGeometry.Topology.ThreeManifold

end

end

section

set_option autoImplicit false
noncomputable section
open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (a : BoundaryAttachment) (hends : endpoint s false ≠ endpoint s true)
  (b : ({p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} ⊕
      {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s true}) →
    OrientedBallChart (mergeFactor N endpoint chart s a none).toClosedOrientedManifold)
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallDistinctLocalMaps.E3) 1})
  (D : SmoothBoundaryAtlas (𝓡 3) 3
    {y : (mergeFactor N endpoint chart s a none).Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1})
  (C' : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (mergeFactor N endpoint chart s a v).Carrier |
      (⟨v, x⟩ : Σ v, (mergeFactor N endpoint chart s a v).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap (mergeFactor N endpoint chart s a)
          (fun e t => (mergeFlag N endpoint chart s a b e t).fst)
          (fun e t => (mergeFlag N endpoint chart s a b e t).snd) p '' ball (0 : PairedBallDistinctLocalMaps.E3) 1})

theorem mergePuncturedFactorHomeomorph_isLocalDiffeomorph :
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
    let _ : ChartedSpace (EuclideanHalfSpace 3) {y : (mergeFactor N endpoint chart s a none).Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1} := D.toChartedSpace
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
      (PairedBallGluing.PuncturedFactor (mergeFactor N endpoint chart s a)
        (fun e t => (mergeFlag N endpoint chart s a b e t).fst)
        (fun e t => (mergeFlag N endpoint chart s a b e t).snd) v) := fun v => (C' v).toChartedSpace
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (mergePuncturedFactorHomeomorph N endpoint chart s a b hends) := by
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞ (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).isManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : (mergeFactor N endpoint chart s a none).Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1} := D.toChartedSpace
  let _ : IsManifold (𝓡∂ 3) ∞ {y : (mergeFactor N endpoint chart s a none).Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallDistinctLocalMaps.E3) 1} := D.isManifold
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor (mergeFactor N endpoint chart s a)
      (fun e t => (mergeFlag N endpoint chart s a b e t).fst)
      (fun e t => (mergeFlag N endpoint chart s a b e t).snd) v) := fun v => (C' v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞
    (PairedBallGluing.PuncturedFactor (mergeFactor N endpoint chart s a)
      (fun e t => (mergeFlag N endpoint chart s a b e t).fst)
      (fun e t => (mergeFlag N endpoint chart s a b e t).snd) v) := fun v => (C' v).isManifold
  dsimp only
  apply (isLocalDiffeomorph_sigma_iff _).mpr
  intro v
  cases v with
  | none =>
    let _ := (C' none).toChartedSpace
    let _ := (C' none).isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let T := (C' none).diffeomorphOfAmbient D (Diffeomorph.refl (𝓡 3) _ ∞)
      (fun x => not_congr (Set.ext_iff.mp (mergeFlag_holes_none N endpoint chart s a b hends (ball 0 1)) x))
    have heq : mergePuncturedFactorHomeomorph N endpoint chart s a b hends ∘ Sigma.mk none =
        Sum.inl ∘ T := by funext x; rfl
    rw [heq]
    exact DifferentialGeometry.isLocalDiffeomorph_comp isLocalDiffeomorph_sum_inl T.isLocalDiffeomorph
  | some v =>
    let _ := (C' (some v)).toChartedSpace
    let _ := (C' (some v)).isManifold
    let _ := (C v.val).toChartedSpace
    let _ := (C v.val).isManifold
    let T := (C' (some v)).diffeomorphOfAmbient (C v.val) (Diffeomorph.refl (𝓡 3) _ ∞)
      (fun x => not_congr (Set.ext_iff.mp (mergeFlag_holes_some N endpoint chart s a b v (ball 0 1)) x))
    have heq : mergePuncturedFactorHomeomorph N endpoint chart s a b hends ∘ Sigma.mk (some v) =
        Sum.inr ∘ (Sigma.mk v ∘ T) := by funext x; rfl
    rw [heq]
    exact DifferentialGeometry.isLocalDiffeomorph_comp isLocalDiffeomorph_sum_inr
      (DifferentialGeometry.isLocalDiffeomorph_comp (isLocalDiffeomorph_sigmaMk v) T.isLocalDiffeomorph)

end DifferentialGeometry.Topology.ThreeManifold

end

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutAlongTori
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem exists_positive_chart {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] {W : Set N} (hW : IsOpen W) {x : N} (hx : x ∈ W) :
    ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N E3 ∞,
      x ∈ φ.source ∧ φ.source ⊆ W ∧ ∀ y ∈ φ.source, 0 < φ y 0 := by
  let e := DifferentialGeometry.Topology.PartialDiffeomorph.extendedChart (I := 𝓡 3) x
  let v : E3 := EuclideanSpace.single 0 1 - e x
  let T : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    { toEquiv := Equiv.addRight v
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  let φ0 : PartialDiffeomorph (𝓡 3) (𝓡 3) N E3 ∞ := e.trans T.toPartialDiffeomorph
  have hx0 : x ∈ φ0.source := ⟨mem_extChartAt_source x, trivial⟩
  have hφ0x : φ0 x = EuclideanSpace.single 0 1 := by
    change e x + v = _
    simp [v]
  let U : Set N := W ∩ (φ0.toOpenPartialHomeomorph.source ∩
    φ0.toOpenPartialHomeomorph ⁻¹' Metric.ball (EuclideanSpace.single 0 (1:ℝ) : E3) (1/2))
  have hU : IsOpen U :=
    hW.inter (φ0.toOpenPartialHomeomorph.isOpen_inter_preimage Metric.isOpen_ball)
  refine ⟨φ0.restrict U hU, ⟨hx0, ⟨hx, hx0, ?_⟩⟩, ?_, ?_⟩
  · change φ0 x ∈ Metric.ball _ _
    rw [hφ0x]; exact Metric.mem_ball_self (by norm_num)
  · intro y hy; exact hy.2.1
  · intro y hy
    have h := hy.2.2.2
    have h2 : dist (φ0 y) (EuclideanSpace.single 0 (1:ℝ) : E3) < 1/2 := h
    have h3 : |φ0 y 0 - 1| ≤ dist (φ0 y) (EuclideanSpace.single 0 (1:ℝ) : E3) := by
      have := PiLp.norm_apply_le (φ0 y - EuclideanSpace.single 0 (1:ℝ)) 0
      rw [dist_eq_norm]
      simpa using this
    have := abs_lt.mp (lt_of_le_of_lt h3 h2)
    change 0 < φ0 y 0
    linarith [this.1]

section Sets

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] (F : CollaredTorusFamily N)

def tubeOpen (i : Fin F.count) : Set N := F.collar i '' (univ ×ˢ Ioo (-1/2 : ℝ) (1/2))

def tubeClosed (i : Fin F.count) : Set N := F.collar i '' (univ ×ˢ Icc (-1/2 : ℝ) (1/2))

def cutSet : Set N := (⋃ i, tubeOpen F i)ᶜ

def cutInt : Set N := (⋃ i, tubeClosed F i)ᶜ

variable {F}

theorem Icc_subset_collar : (univ ×ˢ Icc (-1/2 : ℝ) (1/2) : Set (Torus × ℝ)) ⊆
    signedCollarSource := by
  rintro ⟨t, s⟩ ⟨-, h1, h2⟩
  exact ⟨by linarith, by linarith⟩

theorem isOpen_tubeOpen (i : Fin F.count) : IsOpen (tubeOpen F i) := by
  refine (F.collar i).toOpenPartialHomeomorph.isOpen_image_of_subset_source ?_ ?_
  · exact isOpen_univ.prod isOpen_Ioo
  · change _ ⊆ (F.collar i).source
    rw [F.source_eq]; exact univ_prod_Ioo_half_subset_signedCollarSource

theorem isClosed_tubeClosed [T2Space N] (i : Fin F.count) : IsClosed (tubeClosed F i) := by
  have hc : IsCompact (univ ×ˢ Icc (-1/2 : ℝ) (1/2) : Set (Torus × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  refine (hc.image_of_continuousOn ?_).isClosed
  exact (F.collar i).toOpenPartialHomeomorph.continuousOn.mono (by change _ ⊆ (F.collar i).source; rw [F.source_eq]; exact Icc_subset_collar)

theorem isClosed_cutSet : IsClosed (cutSet F) :=
  (isOpen_iUnion isOpen_tubeOpen).isClosed_compl

theorem isOpen_cutInt [T2Space N] : IsOpen (cutInt F) :=
  (isClosed_iUnion_of_finite isClosed_tubeClosed).isOpen_compl

theorem tubeOpen_subset_tubeClosed (i : Fin F.count) : tubeOpen F i ⊆ tubeClosed F i :=
  image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)

theorem cutInt_subset_cutSet : cutInt F ⊆ cutSet F := by
  intro x hx hx'
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
  exact hx (mem_iUnion.mpr ⟨i, tubeOpen_subset_tubeClosed i hi⟩)

theorem tubeClosed_subset_target (i : Fin F.count) : tubeClosed F i ⊆ (F.collar i).target := by
  rintro _ ⟨p, hp, rfl⟩
  exact (F.collar i).map_source (by rw [F.source_eq]; exact Icc_subset_collar hp)

theorem collar_mem_tubeOpen_iff (i : Fin F.count) {p : Torus × ℝ} (hp : p ∈ signedCollarSource) :
    F.collar i p ∈ tubeOpen F i ↔ -1/2 < p.2 ∧ p.2 < 1/2 := by
  constructor
  · rintro ⟨q, ⟨-, hq⟩, hqp⟩
    have hqs : q ∈ (F.collar i).source := by
      rw [F.source_eq]; exact univ_prod_Ioo_half_subset_signedCollarSource ⟨trivial, hq⟩
    have hps : p ∈ (F.collar i).source := by rw [F.source_eq]; exact hp
    have : q = p := (F.collar i).toOpenPartialHomeomorph.injOn hqs hps hqp
    subst this; exact hq
  · intro h
    exact ⟨p, ⟨trivial, h⟩, rfl⟩

theorem collar_not_mem_tube_other {i j : Fin F.count} (hij : j ≠ i) {y : N}
    (hy : y ∈ (F.collar i).target) : y ∉ tubeOpen F j := by
  intro h
  have : y ∈ (F.collar j).target := by
    obtain ⟨q, hq, rfl⟩ := h
    exact (F.collar j).map_source (by rw [F.source_eq]; exact univ_prod_Ioo_half_subset_signedCollarSource hq)
  exact (Set.disjoint_left.mp (F.disjoint hij.symm)) hy this

theorem exists_boundary_param {x : N} (hx : x ∈ cutSet F) (hx' : x ∉ cutInt F) :
    ∃ (i : Fin F.count) (p : Torus × ℝ), p ∈ signedCollarSource ∧ F.collar i p = x ∧
      (p.2 = 1/2 ∨ p.2 = -1/2) := by
  have : ∃ i, x ∈ tubeClosed F i := by
    by_contra hcon
    push Not at hcon
    exact hx' (by simpa [cutInt] using hcon)
  obtain ⟨i, q, hq, rfl⟩ := this
  refine ⟨i, q, Icc_subset_collar hq, rfl, ?_⟩
  obtain ⟨-, h1, h2⟩ := hq
  by_contra hne
  push Not at hne
  apply hx
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [collar_mem_tubeOpen_iff i (Icc_subset_collar ⟨trivial, h1, h2⟩)]
  exact ⟨lt_of_le_of_ne h1 (Ne.symm hne.2), lt_of_le_of_ne h2 hne.1⟩

theorem collar_mem_cutSet (i : Fin F.count) {p : Torus × ℝ} (hp : p ∈ signedCollarSource)
    (h : 1 / 2 ≤ |p.2|) : F.collar i p ∈ cutSet F := by
  simp only [cutSet, mem_compl_iff, mem_iUnion, not_exists]
  intro j
  by_cases hj : j = i
  · subst hj
    rw [collar_mem_tubeOpen_iff j hp]
    intro hc
    have := abs_lt.mpr ⟨by linarith [hc.1], hc.2⟩
    linarith [this]
  · exact collar_not_mem_tube_other hj
      ((F.collar i).map_source (by rw [F.source_eq]; exact hp))

theorem collar_pm_not_mem_cutInt (i : Fin F.count) (t : Torus) {s : ℝ}
    (hs : s = 1 / 2 ∨ s = -1 / 2) : F.collar i (t, s) ∉ cutInt F := by
  intro h
  apply h
  refine mem_iUnion.mpr ⟨i, (t, s), ⟨trivial, ?_⟩, rfl⟩
  rcases hs with rfl | rfl <;> constructor <;> norm_num

theorem collar_pm_mem_cutSet (i : Fin F.count) (t : Torus) {s : ℝ}
    (hs : s = 1 / 2 ∨ s = -1 / 2) : F.collar i (t, s) ∈ cutSet F := by
  have hp : (t, s) ∈ signedCollarSource := by
    rcases hs with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  refine collar_mem_cutSet i hp ?_
  rcases hs with rfl | rfl <;> norm_num [abs_of_neg]

end Sets

abbrev EuclideanLine := EuclideanSpace ℝ (Fin 1)

def coordLinear : ((EuclideanLine × EuclideanLine) × ℝ) ≃ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 ![x.2, x.1.1 0, x.1.2 0]
  invFun v := ((WithLp.toLp 2 ![v 1], WithLp.toLp 2 ![v 2]), v 0)
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by
    obtain ⟨⟨a, b⟩, r⟩ := x
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · ext i; fin_cases i; simp
    · ext i; fin_cases i; simp
  right_inv v := by ext i; fin_cases i <;> simp

def coordEquiv : ((EuclideanLine × EuclideanLine) × ℝ) ≃L[ℝ] E3 := coordLinear.toContinuousLinearEquiv

theorem coordEquiv_zero (x : (EuclideanLine × EuclideanLine) × ℝ) : coordEquiv x 0 = x.2 := rfl

def coordDiffeo : Diffeomorph ((modelWithCornersSelf ℝ (EuclideanLine × EuclideanLine)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    ((EuclideanLine × EuclideanLine) × ℝ) E3 ∞ where
  toEquiv := coordEquiv.toEquiv
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact coordEquiv.contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact coordEquiv.symm.contDiff.contMDiff

def heightAffine (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun s := ε * s - 1/2
  invFun r := ε * (r + 1/2)
  left_inv s := by rcases hε with rfl | rfl <;> ring
  right_inv r := by rcases hε with rfl | rfl <;> ring
  contMDiff_toFun := ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_const.mul (contDiff_id.add contDiff_const)).contMDiff

section BoundaryChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  (F : CollaredTorusFamily N)

omit [IsManifold (𝓡 3) ∞ N] in
theorem exists_boundary_chart (i : Fin F.count) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (t0 : Torus) :
    ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N E3 ∞,
      F.collar i (t0, ε/2) ∈ φ.source ∧
      (∀ y ∈ φ.source, y ∈ cutSet F ↔ 0 ≤ φ y 0) ∧
      φ (F.collar i (t0, ε/2)) 0 = 0 := by
  let sh : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    (heightAffine ε hε).toPartialDiffeomorph.restrict {s | 0 < ε * s}
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))
  let ch := DifferentialGeometry.Topology.PartialDiffeomorph.extendedChart (I := torusModel) t0
  let pc := DifferentialGeometry.Topology.PartialDiffeomorph.prod ch sh
  let φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N E3 ∞ :=
    (((F.collar i).symm.trans pc).trans coordDiffeo.toPartialDiffeomorph)
  have hform : ∀ y ∈ φ.source, ∃ p ∈ signedCollarSource, F.collar i p = y ∧ 0 < ε * p.2 ∧
      φ y 0 = ε * p.2 - 1/2 := by
    intro y hy
    have h1 : y ∈ (F.collar i).target := hy.1.1
    have h2 : (F.collar i).symm y ∈ pc.source := hy.1.2
    refine ⟨(F.collar i).symm y, ?_, (F.collar i).right_inv h1, ?_, ?_⟩
    · have := (F.collar i).map_target h1
      rwa [F.source_eq] at this
    · exact h2.2.2
    · change coordEquiv ((ch ((F.collar i).symm y).1), (heightAffine ε hε ((F.collar i).symm y).2)) 0 = _
      rfl
  have hp0 : (t0, ε/2) ∈ signedCollarSource := by
    rcases hε with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hsrc : F.collar i (t0, ε/2) ∈ φ.source := by
    have h1 : F.collar i (t0, ε/2) ∈ (F.collar i).target :=
      (F.collar i).map_source (by rw [F.source_eq]; exact hp0)
    have hs : (F.collar i).symm (F.collar i (t0, ε/2)) = (t0, ε/2) :=
      (F.collar i).left_inv (by rw [F.source_eq]; exact hp0)
    have h2 : (F.collar i).symm (F.collar i (t0, ε/2)) ∈ pc.source := by
      rw [hs]
      refine ⟨mem_extChartAt_source t0, trivial, ?_⟩
      change 0 < ε * (ε / 2)
      rcases hε with rfl | rfl <;> norm_num
    exact ⟨⟨h1, h2⟩, trivial⟩
  refine ⟨φ, hsrc, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, rfl, hpos, hv⟩ := hform y hy
    rw [hv]
    have hiff : F.collar i p ∈ cutSet F ↔ ¬ (-1/2 < p.2 ∧ p.2 < 1/2) := by
      simp only [cutSet, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h
        exact (collar_mem_tubeOpen_iff i hp).not.mp (h i)
      · intro h j
        by_cases hj : j = i
        · subst hj; exact (collar_mem_tubeOpen_iff j hp).not.mpr h
        · exact collar_not_mem_tube_other hj ((F.collar i).map_source (by rw [F.source_eq]; exact hp))
    rw [hiff]
    rcases hε with rfl | rfl
    · simp only [one_mul] at hpos ⊢
      constructor
      · intro h; by_contra h'; apply h; constructor <;> linarith
      · intro h h'; linarith [h'.2]
    · simp only [neg_mul, one_mul] at hpos ⊢
      constructor
      · intro h; by_contra h'; apply h; constructor <;> linarith
      · intro h h'; linarith [h'.1]
  · have hs : (F.collar i).symm (F.collar i (t0, ε/2)) = (t0, ε/2) :=
      (F.collar i).left_inv (by rw [F.source_eq]; exact hp0)
    change coordEquiv (ch ((F.collar i).symm (F.collar i (t0, ε/2))).1,
      heightAffine ε hε ((F.collar i).symm (F.collar i (t0, ε/2))).2) 0 = 0
    rw [hs]
    change ε * (ε / 2) - 1/2 = 0
    rcases hε with rfl | rfl <;> norm_num

theorem exists_cut_chart [T2Space N] (x : N) (hx : x ∈ cutSet F) :
    ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N E3 ∞,
      x ∈ φ.source ∧ (∀ y ∈ φ.source, y ∈ cutSet F ↔ 0 ≤ φ y 0) ∧
      (x ∈ cutInt F → 0 < φ x 0) ∧ (x ∉ cutInt F → φ x 0 = 0) := by
  by_cases hint : x ∈ cutInt F
  · obtain ⟨φ, hxφ, hsub, hpos⟩ := exists_positive_chart isOpen_cutInt hint
    refine ⟨φ, hxφ, fun y hy => ?_, fun _ => hpos x hxφ, fun h => absurd hint h⟩
    exact ⟨fun _ => (hpos y hy).le, fun _ => cutInt_subset_cutSet (hsub hy)⟩
  · obtain ⟨i, p, hp, rfl, hp2⟩ := exists_boundary_param hx hint
    obtain ⟨t0, s0⟩ := p
    have hε : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ s0 = ε / 2 := by
      rcases hp2 with h | h
      · exact ⟨1, Or.inl rfl, by change s0 = 1/2 at h; rw [h]⟩
      · exact ⟨-1, Or.inr rfl, by change s0 = -1/2 at h; rw [h]⟩
    obtain ⟨ε, hε1, rfl⟩ := hε
    obtain ⟨φ, hxφ, hiff, hzero⟩ := exists_boundary_chart F i ε hε1 t0
    exact ⟨φ, hxφ, hiff, fun h => absurd h hint, fun _ => hzero⟩

end BoundaryChart

section Atlas

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  (F : CollaredTorusFamily N)

def cutAtlas : SmoothBoundaryAtlas (𝓡 3) 3 (cutSet F) where
  ambientChart x := Classical.choose (exists_cut_chart F x.1 x.2)
  mem_source x := (Classical.choose_spec (exists_cut_chart F x.1 x.2)).1
  mem_iff x := (Classical.choose_spec (exists_cut_chart F x.1 x.2)).2.1

theorem cutAtlas_zero_iff_not_mem_cutInt (x : cutSet F) :
    (cutAtlas F).ambientChart x x.1 0 = 0 ↔ x.1 ∉ cutInt F := by
  have h := Classical.choose_spec (exists_cut_chart F x.1 x.2)
  by_cases hx : x.1 ∈ cutInt F
  · have := h.2.2.1 hx
    exact ⟨fun h0 => absurd h0 this.ne', fun h' => absurd hx h'⟩
  · exact ⟨fun _ => hx, fun _ => h.2.2.2 hx⟩

end Atlas

section Carrier

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

def cutCarrier : CompactCarrier.{u} :=
  letI : SecondCountableTopology M.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.Carrier
  letI : CompactSpace (cutSet F) := isCompact_iff_compactSpace.mp isClosed_cutSet.isCompact
  { kind := .withBoundary
    Carrier := cutSet F
    charts := (cutAtlas F).toChartedSpace
    smooth := (cutAtlas F).isManifold
    secondCountable := inferInstance
    orientation := (cutAtlas F).orientation M.orientation }

def cutIncl : (cutCarrier F).Carrier → M.Carrier := Subtype.val

theorem cutCarrier_kind : (cutCarrier F).kind = .withBoundary := rfl

theorem cutIncl_range : range (cutIncl F) = cutSet F := Subtype.range_coe

theorem cutIncl_isSmoothEmbedding :
    IsSmoothEmbedding (cutCarrier F).model (𝓡 3) ∞ (cutIncl F) :=
  (cutAtlas F).isSmoothEmbedding_subtype_val

theorem cutIncl_mfderiv_bijective (x : (cutCarrier F).Carrier) :
    Function.Bijective (mfderiv (cutCarrier F).model (𝓡 3) (cutIncl F) x) :=
  (cutAtlas F).mfderiv_subtypeVal_bijective x

theorem cutIncl_oriented (x : (cutCarrier F).Carrier) :
    ∃ D : TangentSpace (cutCarrier F).model x ≃L[ℝ]
        TangentSpace (𝓡 3) (cutIncl F x),
      D.toContinuousLinearMap = mfderiv (cutCarrier F).model (𝓡 3) (cutIncl F) x ∧
      Orientation.map (Fin 3) D.toLinearEquiv ((cutCarrier F).orientation.orientation x) =
        M.orientation.orientation (cutIncl F x) :=
  ⟨(cutAtlas F).inclusionDifferentialEquiv x, rfl,
    (cutAtlas F).orientation_map_inclusion M.orientation x⟩

theorem cutIncl_boundary (x : (cutCarrier F).Carrier) :
    x ∈ (cutCarrier F).model.boundary (cutCarrier F).Carrier ↔ x.1 ∉ cutInt F :=
  ((cutAtlas F).isBoundaryPoint_iff x).trans (cutAtlas_zero_iff_not_mem_cutInt F x)

theorem cutIncl_boundary_iff_exists_collar_eq (x : (cutCarrier F).Carrier) :
    x ∈ (cutCarrier F).model.boundary (cutCarrier F).Carrier ↔
      ∃ i, (∃ t, x.1 = F.collar i (t, 1/2)) ∨ (∃ t, x.1 = F.collar i (t, -1/2)) := by
  rw [cutIncl_boundary]
  constructor
  · intro h
    obtain ⟨i, ⟨t, s⟩, hp, hx, hs⟩ := exists_boundary_param x.2 h
    refine ⟨i, ?_⟩
    rcases hs with hs | hs
    · exact Or.inl ⟨t, by rw [← hx]; exact congrArg _ (Prod.ext rfl hs)⟩
    · exact Or.inr ⟨t, by rw [← hx]; exact congrArg _ (Prod.ext rfl hs)⟩
  · rintro ⟨i, ⟨t, ht⟩ | ⟨t, ht⟩⟩
    · rw [ht]; exact collar_pm_not_mem_cutInt i t (Or.inl rfl)
    · rw [ht]; exact collar_pm_not_mem_cutInt i t (Or.inr rfl)

end Carrier

end DifferentialGeometry.RicciFlow.LongTime

module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Coordinates
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.PUnit
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.PUnit
import all Mathlib.Analysis.LocallyConvex.SeparatingDual
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse.RegularLevel

private def firstCoordinateEquiv (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin m) ℝ)).trans
    ((Fin.consEquivL ℝ (fun _ : Fin (m + 1) => ℝ)).trans
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm)

private theorem firstCoordinateEquiv_apply_zero (m : ℕ) (v : ℝ × EuclideanSpace ℝ (Fin m)) :
    firstCoordinateEquiv m v 0 = v.1 := rfl

private def affineDiffeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (c : F) : E ≃ₘ[ℝ] F where
  toFun v := L v + c
  invFun w := L.symm (w - c)
  left_inv v := by simp
  right_inv w := by simp
  contMDiff_toFun := (L.contDiff.add contDiff_const).contMDiff
  contMDiff_invFun := (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

variable {m : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem mfderiv_interiorChart_symm_ne_zero {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : I.IsInteriorPoint x)
    (hreg : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, ℝ)
      (fun z => f ((DifferentialGeometry.Manifold.interiorChart I ∞ x).symm z))
      (DifferentialGeometry.Manifold.interiorChart I ∞ x x) ≠ 0 := by
  set c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  have hxc : x ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hx
  have hcx : c.symm (c x) = x := c.left_inv hxc
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I ∞ c.symm (c x) :=
    c.symm.isLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I ∞ (c.map_source hxc)
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I c.symm (c x) :=
    hloc.mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c.symm (c x)) := hf.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (c x) hfd hd
  intro h
  apply hreg
  have h' : (mfderiv I 𝓘(ℝ, ℝ) f (c.symm (c x))).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I c.symm (c x)) = 0 := hcomp.symm.trans h
  have hz : mfderiv I 𝓘(ℝ, ℝ) f (c.symm (c x)) = 0 := by
    ext v
    obtain ⟨w, hw⟩ := (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective v
    have hw2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I c.symm (c x) w = v := hw
    have hw' := congrArg (fun L => L w) h'
    rw [← hw2]
    simpa using hw'
  rwa [hcx] at hz

private theorem exists_superlevelChart_of_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (a : ℝ) {x : M} (hx : I.IsInteriorPoint x) (hreg : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ φ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) M
        (EuclideanSpace ℝ (Fin (m + 1))) ∞,
      x ∈ φ.source ∧ ∀ y ∈ φ.source, φ y 0 = f y - a := by
  set c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  have hxc : x ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hx
  have hg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, ℝ) ∞
      (fun z => f (c.symm z)) c.target := hf.comp_contMDiffOn c.symm.contMDiffOn
  have hcoord : ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin (m + 1)))
      (ℝ × EuclideanSpace ℝ (Fin m)) ∞,
      c x ∈ Φ.source ∧ ∀ z ∈ Φ.source, (Φ z).1 = f (c.symm z) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    obtain ⟨Φ, hΦx, -, hΦ⟩ :=
      DifferentialGeometry.Manifold.RegularLevel.exists_product_coordinates_of_contMDiffOn
        (m := m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) finrank_euclideanSpace_fin
        c.open_target hg (c.map_source hxc) (mfderiv_interiorChart_symm_ne_zero hf hx hreg)
    exact ⟨Φ, hΦx, hΦ⟩
  obtain ⟨Φ, hΦx, hΦ⟩ := hcoord
  let D := affineDiffeomorph (firstCoordinateEquiv m)
    ((-a) • EuclideanSpace.single 0 1)
  refine ⟨(c.trans Φ).trans D.toPartialDiffeomorph, ⟨⟨hxc, hΦx⟩, mem_univ _⟩, fun y hy => ?_⟩
  change (firstCoordinateEquiv m (Φ (c y)) + (-a) • EuclideanSpace.single 0 1 :
    EuclideanSpace ℝ (Fin (m + 1))) 0 = f y - a
  rw [PiLp.add_apply, firstCoordinateEquiv_apply_zero, hΦ (c y) hy.1.2,
    show f (c.symm.toPartialEquiv (c.toPartialEquiv y)) = f y from congrArg f (c.left_inv hy.1.1)]
  simp [sub_eq_add_neg]

private theorem exists_superlevelChart_of_lt {f : M → ℝ} (hf : Continuous f) {a : ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hax : a < f x) :
    ∃ φ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) M
        (EuclideanSpace ℝ (Fin (m + 1))) ∞,
      x ∈ φ.source ∧ ∀ y ∈ φ.source, a < f y ∧ 0 < φ y 0 := by
  set c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  have hxc : x ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hx
  let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  let T := affineDiffeomorph
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1)))) (e - c x)
  let ψ := c.trans T.toPartialDiffeomorph
  have hψ (y : M) : ψ y = c y + (e - c x) := rfl
  let U : Set M := (ψ.source ∩ ψ ⁻¹' ball e 1) ∩ {y | a < f y}
  have hU : IsOpen U :=
    (ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball).inter
      (isOpen_lt continuous_const hf)
  have hψx : ψ x = e := by rw [hψ]; abel
  refine ⟨DifferentialGeometry.Topology.PartialDiffeomorph.restrict ψ U hU,
    ⟨⟨hxc, mem_univ _⟩, ⟨⟨hxc, mem_univ _⟩, by rw [mem_preimage, hψx]; exact mem_ball_self one_pos⟩,
      hax⟩, fun y hy => ⟨hy.2.2, ?_⟩⟩
  have hb : ψ y ∈ ball e 1 := hy.2.1.2
  rw [mem_ball, dist_eq_norm] at hb
  have h0 := (PiLp.norm_apply_le (ψ y - e) 0).trans_lt hb
  have he0 : e 0 = 1 := by simp [e]
  change 0 < ψ y 0
  rw [PiLp.sub_apply, he0, Real.norm_eq_abs] at h0
  linarith [neg_abs_le (ψ y 0 - 1)]

omit [IsManifold I ∞ M] in
private theorem exists_chart_ne_zero (hm : 1 ≤ m)
    (φ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) M
      (EuclideanSpace ℝ (Fin (m + 1))) ∞)
    {x : M} (hx : x ∈ φ.source) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) M
        (EuclideanSpace ℝ (Fin (m + 1))) ∞,
      x ∈ ψ.source ∧ ψ x ≠ 0 ∧ ∀ y ∈ ψ.source, y ∈ φ.source ∧ ψ y 0 = φ y 0 := by
  by_cases h : φ x = 0
  · let j : Fin (m + 1) := ⟨1, by omega⟩
    let T := affineDiffeomorph
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1))))
      (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin (m + 1)))
    refine ⟨φ.trans T.toPartialDiffeomorph, ⟨hx, mem_univ _⟩, ?_, fun y hy => ⟨hy.1, ?_⟩⟩
    · change φ x + EuclideanSpace.single j 1 ≠ 0
      rw [h, zero_add]
      intro hz
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v j) hz
      exact one_ne_zero hc
    · change (φ y + EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin (m + 1))) 0 = φ y 0
      have h0j : (0 : Fin (m + 1)) ≠ j := by
        intro h
        have := congrArg Fin.val h
        simp [j] at this
      simp only [PiLp.add_apply, PiLp.single_apply, add_eq_left, ite_eq_right_iff, one_ne_zero,
        imp_false, ne_eq]
      exact h0j
  · exact ⟨φ, hx, h, fun y hy => ⟨hy, rfl⟩⟩

theorem exists_superlevelChart {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (hm : 1 ≤ m)
    (hint : ∀ x, a ≤ f x → I.IsInteriorPoint x)
    (hreg : ∀ x, f x = a → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (x : {x | a ≤ f x}) :
    ∃ φ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) M
        (EuclideanSpace ℝ (Fin (m + 1))) ∞,
      x.val ∈ φ.source ∧ (∀ y ∈ φ.source, y ∈ {x | a ≤ f x} ↔ 0 ≤ φ y 0) ∧
      (∀ y ∈ φ.source, φ y 0 = 0 ↔ f y = a) ∧ φ x.val ≠ 0 := by
  rcases eq_or_lt_of_le (show a ≤ f x from x.2) with hxa | hxa
  · obtain ⟨φ, hφx, hφ⟩ := exists_superlevelChart_of_eq hf a (hint x x.2) (hreg x hxa.symm)
    obtain ⟨ψ, hψx, hψ0, hψ⟩ := exists_chart_ne_zero hm φ hφx
    refine ⟨ψ, hψx, fun y hy => ?_, fun y hy => ?_, hψ0⟩
    · rw [(hψ y hy).2, hφ y (hψ y hy).1, sub_nonneg]
      rfl
    · rw [(hψ y hy).2, hφ y (hψ y hy).1, sub_eq_zero]
  · obtain ⟨φ, hφx, hφ⟩ := exists_superlevelChart_of_lt hf.continuous (hint x x.2) hxa
    refine ⟨φ, hφx, fun y hy => iff_of_true (hφ y hy).1.le (hφ y hy).2.le,
      fun y hy => iff_of_false (hφ y hy).2.ne' (hφ y hy).1.ne', fun h => ?_⟩
    have h0 := (hφ x hφx).2
    rw [h] at h0
    simp at h0

def superlevelAtlas {f : M → ℝ} (hm : 1 ≤ m) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (hint : ∀ x, a ≤ f x → I.IsInteriorPoint x)
    (hreg : ∀ x, f x = a → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    SmoothBoundaryAtlas I (m + 1) {x | a ≤ f x} where
  ambientChart x := Classical.choose (exists_superlevelChart hf hm hint hreg x)
  mem_source x := (Classical.choose_spec (exists_superlevelChart hf hm hint hreg x)).1
  mem_iff x := (Classical.choose_spec (exists_superlevelChart hf hm hint hreg x)).2.1

theorem superlevelAtlas_isBoundaryPoint_iff {f : M → ℝ} (hm : 1 ≤ m)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (hint : ∀ x, a ≤ f x → I.IsInteriorPoint x)
    (hreg : ∀ x, f x = a → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (x : {x | a ≤ f x}) :
    letI := (superlevelAtlas hm hf hint hreg).toChartedSpace
    (𝓡∂ (m + 1)).IsBoundaryPoint x ↔ f x = a := by
  rw [(superlevelAtlas hm hf hint hreg).isBoundaryPoint_iff]
  exact (Classical.choose_spec (exists_superlevelChart hf hm hint hreg x)).2.2.1 x.val
    (Classical.choose_spec (exists_superlevelChart hf hm hint hreg x)).1

private def interiorModelInverse (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I
      (EuclideanSpace ℝ (Fin (m + 1))) H ∞ where
  toFun := I.symm
  invFun := I
  source := interior (range I)
  target := I ⁻¹' interior (range I)
  map_source' v hv := by
    change I (I.symm v) ∈ interior (range I)
    rwa [I.right_inv (interior_subset hv)]
  map_target' _ hy := hy
  left_inv' _ hv := I.right_inv (interior_subset hv)
  right_inv' y _ := I.left_inv y
  open_source := isOpen_interior
  open_target := isOpen_interior.preimage I.continuous
  contMDiffOn_toFun := (I.contMDiffOn_symm (n := ∞)).mono interior_subset
  contMDiffOn_invFun := I.contMDiff.contMDiffOn

private theorem exists_mem_interior_range_ne_zero
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H) :
    ∃ w ∈ interior (range I), w ≠ 0 := by
  obtain ⟨p, hp⟩ := I.nonempty_interior
  by_cases hp0 : p = 0
  · have h1 : ∀ᶠ y in 𝓝[≠] p, y ∈ interior (range I) :=
      nhdsWithin_le_nhds (isOpen_interior.mem_nhds hp)
    have h2 : ∀ᶠ y in 𝓝[≠] p, y ≠ p := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    exact ⟨y, hy1, hp0 ▸ hy2⟩
  · exact ⟨p, hp, hp0⟩

theorem isSmoothEmbedding_superlevel_val {f : M → ℝ} (hm : 1 ≤ m)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {a : ℝ} (hint : ∀ x, a ≤ f x → I.IsInteriorPoint x)
    (hreg : ∀ x, f x = a → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    letI := (superlevelAtlas hm hf hint hreg).toChartedSpace
    Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) I ∞
      (Subtype.val : {x | a ≤ f x} → M) := by
  set C := superlevelAtlas hm hf hint hreg
  let _ := C.toChartedSpace
  let _ := C.isManifold
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) ?_,
    _root_.Topology.IsEmbedding.subtypeVal⟩
  intro x
  let A := C.ambientChart x
  have hAx : A x.val ≠ 0 := (Classical.choose_spec (exists_superlevelChart hf hm hint hreg x)).2.2.2
  obtain ⟨w, hw, hw0⟩ := exists_mem_interior_range_ne_zero I
  obtain ⟨L, hL⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hAx hw0
  let b := (A.trans L.toDiffeomorph.toPartialDiffeomorph).trans (interiorModelInverse I)
  have hbx : x.val ∈ b.source :=
    ⟨⟨C.mem_source x, mem_univ _⟩, show L (A x.val) ∈ interior (range I) by rw [hL]; exact hw⟩
  have hbmax : b.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas I ∞ M :=
    b.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      b.contMDiffOn_toFun b.contMDiffOn_invFun
  let s : Set {x | a ≤ f x} := Subtype.val ⁻¹' b.source
  have hs : IsOpen s := b.open_source.preimage continuous_subtype_val
  let d := (C.chart x).restr s
  have hdsource : d.source = (C.chart x).source ∩ s := by
    rw [OpenPartialHomeomorph.restr_source, hs.interior_eq]
  have hdmax : d ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ {x | a ≤ f x} :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ (m + 1)))
      (IsManifold.chart_mem_maximalAtlas x) hs
  have hformula (y : {x | a ≤ f x}) (hy : y ∈ (C.chart x).source) (hyb : y.val ∈ b.source) :
      b.toOpenPartialHomeomorph.extend I y.val =
        L ((C.chart x).extend (𝓡∂ (m + 1)) y) := by
    change I (I.symm (L (A y.val))) = L ((C.chart x y).val)
    rw [I.right_inv (interior_subset (show L (A y.val) ∈ interior (range I) from hyb.2))]
    exact congrArg L (OpenPartialHomeomorph.restrictSubtypes_apply
      (C.ambientChart x).toOpenPartialHomeomorph {x | a ≤ f x}
      {v : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ v 0} x (0 : EuclideanHalfSpace (m + 1))
      (C.mem_iff x) y hy).symm
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin (m + 1))) PUnit.{1}).trans L)
    d b.toOpenPartialHomeomorph (by rw [hdsource]; exact ⟨C.mem_source x, hbx⟩) hbx hdmax hbmax
    (fun y hy => by rw [hdsource] at hy; exact hy.2) ?_
  intro u hu
  let y := (d.extend (𝓡∂ (m + 1))).symm u
  have hy : y ∈ d.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (d.extend (𝓡∂ (m + 1))).map_target hu
  rw [hdsource] at hy
  change b.toOpenPartialHomeomorph.extend I y.val = L u
  rw [hformula y hy.1 hy.2]
  exact congrArg L ((d.extend (𝓡∂ (m + 1))).right_inv hu)

end DifferentialGeometry.Topology.Morse.RegularLevel

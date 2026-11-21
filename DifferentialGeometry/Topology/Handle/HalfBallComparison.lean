module

public import DifferentialGeometry.Topology.Handle.BallPairExtension
public import DifferentialGeometry.Topology.Handle.HalfBallAmbientRounding
public import DifferentialGeometry.Topology.Handle.RoundedHalfBallDisk
public import DifferentialGeometry.Topology.Manifold.AmbientCornerRoundingComparison
public import DifferentialGeometry.Topology.Manifold.SectorRoundingComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.RealSqrt
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open Set Metric
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable (m : ℕ)

open scoped EuclideanSpace

section BoundaryDisk

theorem exists_diffeomorph_eqOn_of_diffeomorphic_balls
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (D₀ D₁ : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    {A B : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))}
    (hD₀ : D₀ '' closedBall 0 1 = A) (hD₁ : D₁ '' closedBall 0 1 = B)
    (hc : c.toOpenPartialHomeomorph.IsImage A B)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    {R : ℝ} (hR : 0 < R) (hφ : closedBall 0 R ⊆ φ.source)
    (hsource : ∀ x ∈ closedBall 0 R, D₀ (φ x).val ∈ c.source)
    {K : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))} (hK : IsCompact K)
    (hKφ : K ⊆ D₀ '' (Subtype.val '' (φ '' ball 0 R))) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' A = B ∧ ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ c.source ∧ EqOn Q c V := by
  let E := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let F := (D₀.toPartialDiffeomorph.trans c).trans D₁.symm.toPartialDiffeomorph
  have hFs : F.source = D₀ ⁻¹' c.source := by
    ext x
    change ((x ∈ (univ : Set E) ∧ D₀ x ∈ c.source) ∧ c (D₀ x) ∈ (univ : Set E)) ↔ _
    simp
  have hF (x : E) : F x = D₁.symm (c (D₀ x)) := rfl
  have h₀ (x : E) : D₀ x ∈ A ↔ x ∈ closedBall 0 1 := by
    rw [← hD₀]
    exact D₀.injective.mem_set_image
  have h₁ (x : E) : D₁.symm x ∈ closedBall 0 1 ↔ x ∈ B := by
    rw [← hD₁]
    exact (Set.mem_image_iff_of_inverse D₁.symm_apply_apply D₁.apply_symm_apply).symm
  have hFi : F.toOpenPartialHomeomorph.IsImage (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    change F x ∈ closedBall 0 1 ↔ x ∈ closedBall 0 1
    rw [hF, h₁]
    have hx' : D₀ x ∈ c.source := by
      have hs : x ∈ F.source := hx
      rwa [hFs] at hs
    exact (hc hx').trans (h₀ x)
  have hFb : MapsTo F (closedBall 0 1 ∩ F.source) (closedBall 0 1) :=
    fun x hx => (hFi hx.2).mpr hx.1
  have hFsphere : MapsTo F (sphere 0 1 ∩ F.source) (sphere 0 1) := by
    intro x hx
    have h := hFi.frontier hx.2
    rw [frontier_closedBall _ one_ne_zero] at h
    exact h.mpr hx.1
  have hFφ (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ closedBall 0 R) :
      (φ x).val ∈ F.source := by
    rw [hFs]
    exact hsource x hx
  have hK' : IsCompact (D₀.symm '' K) := hK.image D₀.symm.continuous
  have hKφ' : D₀.symm '' K ⊆ Subtype.val '' (φ '' ball 0 R) := by
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hKφ hy
    simpa only [D₀.symm_apply_apply] using hw
  obtain ⟨q, hq, U, hU, hKU, hUF, heq⟩ :=
    F.exists_diffeomorph_eqOn_of_boundary_disk_chart m φ hR hφ hFφ hFsphere hFb hK' hKφ'
  let Q := (D₀.symm.trans q).trans D₁
  let V := D₀ '' U
  refine ⟨Q, ?_, V, D₀.toHomeomorph.isOpenMap U hU, ?_, ?_, ?_⟩
  · rw [← hD₀, ← hD₁]
    change (D₁ ∘ q ∘ D₀.symm) '' (D₀ '' closedBall 0 1) = D₁ '' closedBall 0 1
    rw [image_comp, image_comp, image_image D₀.symm D₀]
    simp only [D₀.symm_apply_apply, image_id']
    rw [hq]
  · intro x hx
    exact ⟨D₀.symm x, hKU (mem_image_of_mem D₀.symm hx), D₀.apply_symm_apply x⟩
  · rintro x ⟨y, hy, rfl⟩
    have h := hUF hy
    rwa [hFs] at h
  · rintro x ⟨y, hy, rfl⟩
    change D₁ (q (D₀.symm (D₀ y))) = c (D₀ y)
    rw [D₀.symm_apply_apply, heq hy, hF, D₁.apply_symm_apply]

theorem exists_diffeomorph_eqOn_neighborhood_of_boundary_disk
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (D₀ D₁ : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    {A B : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))}
    (hD₀ : D₀ '' closedBall 0 1 = A) (hD₁ : D₁ '' closedBall 0 1 = B)
    (hc : c.toOpenPartialHomeomorph.IsImage A B)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    (hφ : closedBall 0 1 ⊆ φ.source)
    (hsource : ∀ x ∈ closedBall 0 1, D₀ (φ x).val ∈ c.source) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' A = B ∧ ∃ V, IsOpen V ∧
        D₀ '' (Subtype.val '' (φ '' closedBall 0 1)) ⊆ V ∧ V ⊆ c.source ∧ EqOn Q c V := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let f : E → EuclideanSpace ℝ (Fin ((m + 1) + 1)) := fun x => D₀ (φ x).val
  have hf : ContinuousOn f φ.source := D₀.continuous.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn φ.toOpenPartialHomeomorph.continuousOn)
  let U := φ.source ∩ f ⁻¹' c.source
  have hU : IsOpen U := hf.isOpen_inter_preimage φ.open_source c.open_source
  have hballU : closedBall 0 1 ⊆ U := fun x hx => ⟨hφ hx, hsource x hx⟩
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open hU hballU
  rw [thickening_closedBall hδ zero_le_one] at hδU
  let R : ℝ := 1 + δ / 2
  have hR : 1 < R := by dsimp [R]; linarith
  have hRU : closedBall (0 : E) R ⊆ U :=
    (closedBall_subset_ball (by dsimp [R]; linarith : R < δ + 1)).trans hδU
  let K := D₀ '' (Subtype.val '' (φ '' closedBall 0 1))
  have hK : IsCompact K := by
    exact (((isCompact_closedBall (0 : E) 1).image_of_continuousOn
      (φ.toOpenPartialHomeomorph.continuousOn.mono hφ)).image continuous_subtype_val).image D₀.continuous
  have hKφ : K ⊆ D₀ '' (Subtype.val '' (φ '' ball 0 R)) :=
    image_mono (image_mono (image_mono (closedBall_subset_ball hR)))
  exact c.exists_diffeomorph_eqOn_of_diffeomorphic_balls m D₀ D₁ hD₀ hD₁ hc φ
    (zero_lt_one.trans hR) (fun x hx => (hRU hx).1) (fun x hx => (hRU hx).2) hK hKφ

theorem exists_diffeomorph_eqOn_neighborhood_of_rounded_corner_disk
    {P : Type*} [TopologicalSpace P]
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin ((m + 1) + 1))) (P × (ℝ × ℝ)))
    {A B : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))}
    (hc : c.toOpenPartialHomeomorph.IsImage A B) (ε : ℝ)
    (D₀ D₁ : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    (hD₀ : D₀ '' closedBall 0 1 = e.smoothAbsQuadrantSet A ε)
    (hD₁ : D₁ '' closedBall 0 1 =
      (c.symm.toOpenPartialHomeomorph.trans e).smoothAbsQuadrantSet B ε)
    (φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1) ∞)
    (hφ : closedBall 0 1 ⊆ φ.source)
    (hsource : ∀ x ∈ closedBall 0 1, D₀ (φ x).val ∈ c.source) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' e.smoothAbsQuadrantSet A ε =
        (c.symm.toOpenPartialHomeomorph.trans e).smoothAbsQuadrantSet B ε ∧
      ∃ V, IsOpen V ∧ D₀ '' (Subtype.val '' (φ '' closedBall 0 1)) ⊆ V ∧
        V ⊆ c.source ∧ EqOn Q c V := by
  exact c.exists_diffeomorph_eqOn_neighborhood_of_boundary_disk m D₀ D₁ hD₀ hD₁
    (hc.smoothAbsQuadrantSet e ε) φ hφ hsource

end BoundaryDisk

section RoundedHalfBall

theorem exists_diffeomorph_roundedHalfBall_comparison
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {B : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))} {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 2)
    (hD : D '' closedBall 0 1 = B)
    (hc : c.toOpenPartialHomeomorph.IsImage
      {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} B)
    (hK : (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm ''
      (closedBall 0 1 ×ˢ {(0 : ℝ)}) ⊆ c.source)
    (hstrip : {p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × (ℝ × ℝ) |
      0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      ((c.symm.toOpenPartialHomeomorph.trans
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).toHomeomorph.toOpenPartialHomeomorph).trans
          (OpenPartialHomeomorph.halfBallCorner 1 v)).target) :
    ∃ Q : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      Q '' {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} = B ∧
      ∃ V, IsOpen V ∧
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) => (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm
          (DifferentialGeometry.Topology.Handle.halfBallRounding 1 ε (x, 0))) '' closedBall 0 1 ⊆ V ∧
        V ⊆ c.source ∧ EqOn Q c V := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)
  let e := OpenPartialHomeomorph.halfBallCorner 1 v
  let d := (c.symm.toOpenPartialHomeomorph.trans L.toHomeomorph.toOpenPartialHomeomorph).trans e
  have hsource (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ closedBall 0 1) :
      L.symm (DifferentialGeometry.Topology.Handle.halfBallRounding 1 ε (x, 0)) ∈ c.source := by
    have hraw : L.symm (x, 0) ∈ c.source := hK ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
    by_cases hx0 : x = 0
    · subst x
      simpa only [DifferentialGeometry.Topology.Handle.halfBallRounding_zero_fst] using hraw
    · have hxs : (x, (0 : ℝ)) ∈ e.source := hx0
      have hdt : e (x, 0) ∈ d.target := by
        refine ⟨e.map_source hxs, ?_⟩
        change (True ∧ L.symm (e.symm (e (x, 0))) ∈ c.source)
        rwa [e.left_inv hxs, true_and]
      have hq : 0 ≤ (e (x, 0)).2.1 ∧ 0 ≤ (e (x, 0)).2.2 := by
        have hn := mem_closedBall_zero_iff.mp hx
        change 0 ≤ 1 ^ 2 - ‖x‖ ^ 2 - 0 ^ 2 ∧ 0 ≤ (0 : ℝ)
        exact ⟨by nlinarith [norm_nonneg x], le_rfl⟩
      have hnew := d.smoothAbsQuadrantMap_coordinate_mem_target hε hstrip hdt hq
      have hnewsource : L.symm (e.symm ((e (x, 0)).1,
          Real.smoothAbs.quadrantMap ε (e (x, 0)).2)) ∈ c.source := hnew.2.2
      have heq := DifferentialGeometry.Topology.Handle.halfBallRounding_halfBallCorner_symm
        1 ε v (e.map_source hxs)
      change DifferentialGeometry.Topology.Handle.halfBallRounding 1 ε (e.symm (e (x, 0))) =
        e.symm ((e (x, 0)).1, Real.smoothAbs.quadrantMap ε (e (x, 0)).2) at heq
      rw [e.left_inv hxs] at heq
      rwa [← heq] at hnewsource
  obtain ⟨D₀, ψ, hD₀, _, hψs, hψ⟩ :=
    DifferentialGeometry.Topology.Handle.exists_partialDiffeomorph_roundedHalfBall_disk (m + 1) hε hsmall
  obtain ⟨Q, hQ, V, hV, hKV, hVc, hQV⟩ :=
    c.exists_diffeomorph_eqOn_neighborhood_of_boundary_disk m D₀ D hD₀ hD hc ψ hψs (by
      intro x hx
      rw [hψ x (hψs hx)]
      exact hsource x hx)
  refine ⟨Q, hQ, V, hV, ?_, hVc, hQV⟩
  rintro z ⟨x, hx, rfl⟩
  apply hKV
  refine ⟨(ψ x).val, ⟨ψ x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
  exact hψ x (hψs hx)

end RoundedHalfBall

section HalfBall

theorem exists_diffeomorph_halfBall_comparison
    (c : PartialDiffeomorph (𝓡 ((m + 1) + 1)) (𝓡 ((m + 1) + 1))
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))) (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ∞)
    (D : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin ((m + 1) + 1))))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {A : Set (EuclideanSpace ℝ (Fin ((m + 1) + 1)))} {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 2)
    (hc : c.toOpenPartialHomeomorph.IsImage
      {z | ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1) z).2} A)
    (hK : (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm ''
      (closedBall 0 1 ×ˢ {(0 : ℝ)}) ⊆ c.source)
    (hstrip : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) ×ˢ
      closedBall (0 : ℝ × ℝ) ε ⊆
      ((c.symm.toOpenPartialHomeomorph.trans
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).toHomeomorph.toOpenPartialHomeomorph).trans
          (OpenPartialHomeomorph.halfBallCorner 1 v)).target)
    (hD : D '' closedBall 0 1 =
      ((c.symm.toOpenPartialHomeomorph.trans
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).toHomeomorph.toOpenPartialHomeomorph).trans
          (OpenPartialHomeomorph.halfBallCorner 1 v)).smoothAbsQuadrantSet A ε) :
    ∃ F : (EuclideanSpace ℝ (Fin ((m + 1) + 1))) ≃ₘ[ℝ]
        (EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      F '' {z | ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1) z).2} = A ∧
      ∃ U, IsOpen U ∧
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm ''
          (closedBall 0 1 ×ˢ {(0 : ℝ)}) ⊆ U ∧ U ⊆ c.source ∧ EqOn F c U := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let M := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let ep := PartialDiffeomorph.halfBallCorner (n := m) 1 v
  let e := L.toDiffeomorph.toPartialDiffeomorph.trans ep
  let f := c.symm.trans e
  let H : Set M := {z | ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (L z).2}
  let Hp : Set (E × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2}
  let K := L.symm '' (closedBall (0 : E) 1 ×ˢ {(0 : ℝ)})
  let Z := (univ : Set (sphere (0 : E) 1)) ×ˢ {(0 : ℝ × ℝ)}
  have hf : f.toOpenPartialHomeomorph =
      (c.symm.toOpenPartialHomeomorph.trans L.toHomeomorph.toOpenPartialHomeomorph).trans
        (OpenPartialHomeomorph.halfBallCorner 1 v) := by
    exact (OpenPartialHomeomorph.trans_assoc _ _ _).symm
  have hstripf : (univ : Set (sphere (0 : E) 1)) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ f.target := by
    rw [show f.target = f.toOpenPartialHomeomorph.target from rfl, hf]
    exact hstrip
  have htri : {p : sphere (0 : E) 1 × (ℝ × ℝ) |
      0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ f.target := by
    intro p hp
    apply hstripf
    refine ⟨mem_univ _, ?_⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.1, abs_of_nonneg hp.2.1]
    constructor <;> linarith [hp.1, hp.2.1, hp.2.2]
  have hraw₀ : ∀ p ∈ e.target, e.symm p ∈ H ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
    intro p hp
    have h := OpenPartialHomeomorph.halfBallCorner_symm_mem_halfBall 1 v hp.1
    change (‖L.symm (ep.symm p)‖ ^ 2 ≤ 1 ∧ 0 ≤ (L (L.symm (ep.symm p))).2) ↔ _
    rw [L.apply_symm_apply, EuclideanSpace.norm_sq_equivProdLast_symm]
    change (‖(ep.symm p).1‖ ^ 2 + (ep.symm p).2 ^ 2 ≤ 1 ^ 2 ∧ 0 ≤ (ep.symm p).2) ↔ _ at h
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h
  have hraw₁ : ∀ p ∈ f.target, f.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
    intro p hp
    exact (hc hp.2).trans (hraw₀ p hp.1)
  have hL : L.symm.toHomeomorph.toOpenPartialHomeomorph.IsImage Hp H := by
    intro p hp
    change (‖L.symm p‖ ^ 2 ≤ 1 ∧ 0 ≤ (L (L.symm p)).2) ↔ _
    rw [L.apply_symm_apply, EuclideanSpace.norm_sq_equivProdLast_symm]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hmodel : e.toOpenPartialHomeomorph.smoothAbsQuadrantSet H ε =
      {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} := by
    have hh := hL.smoothAbsQuadrantSet (OpenPartialHomeomorph.halfBallCorner 1 v) ε
    ext z
    have hz := hh (x := L z) (mem_univ _)
    change L.symm (L z) ∈ e.toOpenPartialHomeomorph.smoothAbsQuadrantSet H ε ↔
      L z ∈ (OpenPartialHomeomorph.halfBallCorner 1 v).smoothAbsQuadrantSet Hp ε at hz
    have hprod := OpenPartialHomeomorph.smoothAbsQuadrantSet_halfBallCorner 1 v hε
      (by simpa using hsmall.trans (by norm_num : (1 : ℝ) / 2 < 1))
    simp only [one_pow] at hprod
    change (OpenPartialHomeomorph.halfBallCorner 1 v).smoothAbsQuadrantSet Hp ε = _ at hprod
    rw [L.symm_apply_apply, hprod] at hz
    change z ∈ e.toOpenPartialHomeomorph.smoothAbsQuadrantSet H ε ↔ _
    rw [hz]
    change Real.smoothMax ε (‖(L z).1‖ ^ 2 + (L z).2 ^ 2 - 1) (-(L z).2) ≤ 0 ↔
      Real.smoothMax ε (‖z‖ ^ 2 - 1) (-(L z).2 - 0) ≤ 0
    rw [EuclideanSpace.norm_sq_equivProdLast (m + 1) z]
    simp only [Real.norm_eq_abs, sq_abs, sub_zero]
    rfl
  obtain ⟨R₀, R₁, h₀, _, _, hCs₀, hfix₀, _, hq₀, _, _,
    _, _, _, _, _, _, hq₁, _, _, _, _, _, _, hcompare⟩ :=
    c.exists_diffeomorph_smoothAbs_corner_comparison e hε hstripf
  have hR₀ : R₀ '' H =
      {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0} :=
    (hq₀ H hraw₀).trans hmodel
  have hR₁ : R₁ '' A = f.toOpenPartialHomeomorph.smoothAbsQuadrantSet A ε := hq₁ A hraw₁
  have hcround := hc.smoothAbsQuadrantSet e.toOpenPartialHomeomorph ε
  rw [hmodel] at hcround
  change c.toOpenPartialHomeomorph.IsImage
    {z | DifferentialGeometry.Topology.Handle.roundedHalfBallFunction (m + 1) ε 0 z ≤ 0}
    (f.toOpenPartialHomeomorph.smoothAbsQuadrantSet A ε) at hcround
  rw [hf] at hcround
  obtain ⟨Q, hQ, V, hV, hKV, hVc, hQV⟩ :=
    c.exists_diffeomorph_roundedHalfBall_comparison m D v hε hsmall hD hcround hK
      (by
        have htri' := htri
        change {p : sphere (0 : E) 1 × (ℝ × ℝ) |
          0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ f.toOpenPartialHomeomorph.target at htri'
        rw [hf] at htri'
        exact htri')
  have hmark (x : E) (hx : x ∈ closedBall 0 1) :
      R₀ (L.symm (x, 0)) = L.symm (DifferentialGeometry.Topology.Handle.halfBallRounding 1 ε (x, 0)) := by
    by_cases hx0 : x = 0
    · subst x
      rw [DifferentialGeometry.Topology.Handle.halfBallRounding_zero_fst]
      apply hfix₀
      intro hh
      have hs := hCs₀ hh
      change True ∧ (L (L.symm (0, 0))).1 ≠ 0 at hs
      exact hs.2 (congrArg Prod.fst (L.apply_symm_apply (0, 0)))
    · have hxs : L.symm (x, 0) ∈ e.source := by
        change True ∧ (L (L.symm (x, 0))).1 ≠ 0
        simpa only [L.apply_symm_apply, true_and] using hx0
      rw [h₀ _ hxs]
      change L.symm (ep.symm ((ep (L (L.symm (x, 0)))).1,
        Homeomorph.smoothAbsCorner hε (ep (L (L.symm (x, 0)))).2)) = _
      rw [L.apply_symm_apply]
      apply congrArg L.symm
      exact (DifferentialGeometry.Topology.Handle.halfBallRounding_eq_smoothAbsCorner 1 v hε
        (by have hn := mem_closedBall_zero_iff.mp hx
            change ‖x‖ ^ 2 + 0 ^ 2 ≤ 1 ^ 2 ∧ 0 ≤ (0 : ℝ)
            exact ⟨by nlinarith [norm_nonneg x], le_rfl⟩) (Or.inr rfl) hx0).symm
  have hRKV : R₀ '' K ⊆ V := by
    rintro z ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst t
    rw [hmark x hx]
    exact hKV ⟨x, hx, rfl⟩
  have hZK : e.symm '' Z ⊆ K := by
    rintro z ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    have hw0 : w = 0 := hw
    subst w
    refine ⟨(θ.val, 0), ⟨sphere_subset_closedBall θ.property, rfl⟩, ?_⟩
    change L.symm (θ.val, 0) = L.symm (Real.sqrt (1 ^ 2 - 0 - 0 ^ 2) • θ.val, 0)
    norm_num
  have hQAB : Q '' (R₀ '' H) = R₁ '' A := by
    rw [hR₀, hR₁, hf]
    exact hQ
  obtain ⟨F, _, hFA, hU, _, hFc⟩ := hcompare Q V hV
    ((image_mono hZK).trans hRKV) (hQV.mono inter_subset_left) H A hQAB
  exact ⟨F, hFA, c.source ∩ R₀ ⁻¹' V, hU,
    fun x hx => ⟨hK hx, hRKV ⟨x, hx, rfl⟩⟩, inter_subset_left, hFc⟩

end HalfBall

end PartialDiffeomorph

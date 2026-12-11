module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Construction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

section FoldContent

variable (M N Q : ConnectedClosedOrientedManifold.{u} 3)
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)
  (fL : c.toBallChart.Punctured → Q.Carrier) (fR : d.toBallChart.Punctured → Q.Carrier)
  (hcross : ∀ x y, fL x = fR y ↔ ∃ z,
    c.toBallChart.boundaryMap z = x ∧ d.toBallChart.boundaryMap (a.1 z) = y)

include hcross in
theorem connectedSumFold_relation :
    ∀ x y, adjunctionRel c.toBallChart.boundaryMap
      (d.toBallChart.boundaryMap ∘ a.1) x y → Sum.elim fL fR x = Sum.elim fL fR y := by
  rintro x y ⟨z, h | h⟩
  · rcases h with ⟨rfl, rfl⟩
    exact (hcross _ _).mpr ⟨z, rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ((hcross _ _).mpr ⟨z, rfl, rfl⟩).symm

def connectedSumFold :
    ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph → Q.Carrier :=
  Quot.lift (Sum.elim fL fR) (connectedSumFold_relation M N Q c d a fL fR hcross)

theorem connectedSumFold_left (x : c.toBallChart.Punctured) :
    connectedSumFold M N Q c d a fL fR hcross
      (ConnectedSumQuotient.inl c.toBallChart d.toBallChart a.1.toHomeomorph x) = fL x := rfl

theorem connectedSumFold_right (x : d.toBallChart.Punctured) :
    connectedSumFold M N Q c d a fL fR hcross
      (ConnectedSumQuotient.inr c.toBallChart d.toBallChart a.1.toHomeomorph x) = fR x := rfl

omit hcross in
def connectedSumFoldCollar (p : ConnectedSumQuotient.CollarDomain) : Q.Carrier :=
  if ht : 0 ≤ (p.2 : ℝ) then
    fL (c.toBallChart.radialMap p.1 (1 + (p.2 : ℝ)) (by
      have hr := ConnectedSumQuotient.collar_left_radius p.2 ht
      exact ⟨hr.1, le_trans hr.2.le (by norm_num)⟩))
  else
    fR (d.toBallChart.radialMap (a.1 p.1) (1 - (p.2 : ℝ)) (by
      have hr := ConnectedSumQuotient.collar_right_radius p.2 (lt_of_not_ge ht).le
      exact ⟨hr.1, le_trans hr.2.le (by norm_num)⟩))

theorem connectedSumFold_collar :
    connectedSumFold M N Q c d a fL fR hcross ∘
      ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 =
        connectedSumFoldCollar M N Q c d a fL fR := by
  funext p
  by_cases ht : 0 ≤ (p.2 : ℝ)
  · rw [Function.comp_apply, ConnectedSumQuotient.collarMap_of_nonneg _ _ _ _ ht]
    simp only [connectedSumFoldCollar, dite_eq_left ht, connectedSumFold_left]
  · rw [Function.comp_apply,
      ConnectedSumQuotient.collarMap_of_neg _ _ _ _ (lt_of_not_ge ht)]
    simp only [connectedSumFoldCollar, dite_eq_right ht, connectedSumFold_right]

variable (hL : Continuous fL) (hR : Continuous fR)
  (hiL : Injective fL) (hiR : Injective fR)
  (hcover : ∀ y : Q.Carrier, (∃ x, fL x = y) ∨ ∃ x, fR x = y)

include hL hR in
theorem connectedSumFold_continuous :
    Continuous (connectedSumFold M N Q c d a fL fR hcross) :=
  continuous_adjunction_lift _ _
    (connectedSumFold_relation M N Q c d a fL fR hcross) (hL.sumElim hR)

include hiL hiR hcover in
theorem connectedSumFold_bijective :
    Bijective (connectedSumFold M N Q c d a fL fR hcross) := by
  constructor
  · intro x y he
    induction x using Quot.inductionOn with | h x =>
      induction y using Quot.inductionOn with | h y =>
        cases x with
        | inl x =>
          cases y with
          | inl y => exact congrArg (ConnectedSumQuotient.inl _ _ _) (hiL he)
          | inr y =>
            obtain ⟨z, rfl, rfl⟩ := (hcross x y).mp he
            exact ConnectedSumQuotient.boundary_eq _ _ _ z
        | inr x =>
          cases y with
          | inl y =>
            obtain ⟨z, rfl, rfl⟩ := (hcross y x).mp he.symm
            exact (ConnectedSumQuotient.boundary_eq _ _ _ z).symm
          | inr y => exact congrArg (ConnectedSumQuotient.inr _ _ _) (hiR he)
  · intro y
    rcases hcover y with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨ConnectedSumQuotient.inl _ _ _ x, hx⟩
    · exact ⟨ConnectedSumQuotient.inr _ _ _ x, hx⟩

variable
  (hsL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fL ∘ c.toBallChart.interiorToPunctured))
  (hsR : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fR ∘ d.toBallChart.interiorToPunctured))
  (hsC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    (connectedSumFoldCollar M N Q c d a fL fR))

def connectedSumFoldDiffeomorph :
    (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Carrier := by
  let S := smoothConnectedSum M N c d a
  letI := S.charts
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (connectedSumFold M N Q c d a fL fR hcross) := by
    intro y
    rcases ConnectedSumQuotient.interior_collar_cover c.toBallChart d.toBallChart a.1 y with
      ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨p, rfl⟩
    · exact isLocalDiffeomorphAt_of_comp (hsL x) (S.interiorLeft_localDiffeomorph x)
    · exact isLocalDiffeomorphAt_of_comp (hsR x) (S.interiorRight_localDiffeomorph x)
    · apply isLocalDiffeomorphAt_of_comp (f := ConnectedSumQuotient.collarMap _ _ _)
        (g := connectedSumFold M N Q c d a fL fR hcross)
        (hf := S.collar_localDiffeomorph p)
      rw [connectedSumFold_collar]
      exact hsC p
  exact hf.diffeomorphOfBijective
    (connectedSumFold_bijective M N Q c d a fL fR hcross hiL hiR hcover)

theorem connectedSumFoldDiffeomorph_left (x : c.toBallChart.Punctured) :
    connectedSumFoldDiffeomorph M N Q c d a fL fR hcross hiL hiR hcover hsL hsR hsC
      (ConnectedSumQuotient.inl c.toBallChart d.toBallChart a.1.toHomeomorph x) = fL x := by
  change connectedSumFold M N Q c d a fL fR hcross
    (ConnectedSumQuotient.inl c.toBallChart d.toBallChart a.1.toHomeomorph x) = fL x
  exact connectedSumFold_left M N Q c d a fL fR hcross x

theorem connectedSumFoldDiffeomorph_right (x : d.toBallChart.Punctured) :
    connectedSumFoldDiffeomorph M N Q c d a fL fR hcross hiL hiR hcover hsL hsR hsC
      (ConnectedSumQuotient.inr c.toBallChart d.toBallChart a.1.toHomeomorph x) = fR x := by
  change connectedSumFold M N Q c d a fL fR hcross
    (ConnectedSumQuotient.inr c.toBallChart d.toBallChart a.1.toHomeomorph x) = fR x
  exact connectedSumFold_right M N Q c d a fL fR hcross x

end FoldContent

section CollarContent

variable (M N Q : ConnectedClosedOrientedManifold.{u} 3)
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)
  (fL : c.toBallChart.Punctured → Q.Carrier) (fR : d.toBallChart.Punctured → Q.Carrier)

private theorem foldCollar_local_left
    (hsL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (fL ∘ c.toBallChart.interiorToPunctured))
    (p : ConnectedSumQuotient.CollarDomain) (hp : 0 < (p.2 : ℝ)) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (connectedSumFoldCollar M N Q c d a fL fR) p := by
  let S := smoothConnectedSum M N c d a
  let := S.charts
  let x : c.toBallChart.interior :=
    ⟨c.toBallChart.radialMap p.1 (1 + (p.2 : ℝ))
      ⟨by linarith, by linarith [p.2.2.2]⟩,
      ConnectedSumQuotient.radialMap_mem_interior _ _ (by linarith)⟩
  have he : ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 p =
      ConnectedSumQuotient.interiorLeft c.toBallChart d.toBallChart a.1 x := by
    rw [ConnectedSumQuotient.collarMap_of_nonneg _ _ _ _ hp.le]
    rfl
  let hi := S.interiorLeft_localDiffeomorph x
  have hc := S.collar_localDiffeomorph p
  have hv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hi.localInverse
      (ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 p) := by
    rw [he]
    exact hi.localInverse_isLocalDiffeomorphAt
  have hcomp := (hc.comp (𝓡 3) _ hv).comp (𝓡 3) Q.Carrier
    (hsL (hi.localInverse (ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 p)))
  apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ hcomp
  have hinv := hi.localInverse_eventuallyEq_right
  rw [← he] at hinv
  have hnear := hinv.comp_tendsto hc.contMDiffAt.continuousAt.tendsto
  have hpos : ∀ᶠ y : ConnectedSumQuotient.CollarDomain in 𝓝 p, 0 < (y.2 : ℝ) :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).mem_nhds hp
  filter_upwards [hnear, hpos] with y hy hyt
  let xy : c.toBallChart.interior :=
    ⟨c.toBallChart.radialMap y.1 (1 + (y.2 : ℝ))
      ⟨by linarith, by linarith [y.2.2.2]⟩,
      ConnectedSumQuotient.radialMap_mem_interior _ _ (by linarith)⟩
  have hyc : ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 y =
      ConnectedSumQuotient.interiorLeft c.toBallChart d.toBallChart a.1 xy := by
    rw [ConnectedSumQuotient.collarMap_of_nonneg _ _ _ _ hyt.le]
    rfl
  have hxy : hi.localInverse (ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart
      a.1 y) = xy := ConnectedSumQuotient.interiorLeft_injective _ _ _ (hy.trans hyc)
  change connectedSumFoldCollar M N Q c d a fL fR y =
    fL (c.toBallChart.interiorToPunctured (hi.localInverse
      (ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 y)))
  rw [hxy]
  simp only [connectedSumFoldCollar, dite_eq_left hyt.le]
  rfl

private theorem foldCollar_local_right
    (hsR : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (fR ∘ d.toBallChart.interiorToPunctured))
    (p : ConnectedSumQuotient.CollarDomain) (hp : (p.2 : ℝ) < 0) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (connectedSumFoldCollar M N Q c d a fL fR) p := by
  let S := smoothConnectedSum M N c d a
  let := S.charts
  let x : d.toBallChart.interior :=
    ⟨d.toBallChart.radialMap (a.1 p.1) (1 - (p.2 : ℝ))
      ⟨by linarith, by linarith [p.2.2.1]⟩,
      ConnectedSumQuotient.radialMap_mem_interior _ _ (by linarith)⟩
  have he : ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 p =
      ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart a.1 x := by
    rw [ConnectedSumQuotient.collarMap_of_neg _ _ _ _ hp]
    rfl
  let hi := S.interiorRight_localDiffeomorph x
  have hc := S.collar_localDiffeomorph p
  have hv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hi.localInverse
      (ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 p) := by
    rw [he]
    exact hi.localInverse_isLocalDiffeomorphAt
  have hcomp := (hc.comp (𝓡 3) _ hv).comp (𝓡 3) Q.Carrier
    (hsR (hi.localInverse (ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 p)))
  apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ hcomp
  have hinv := hi.localInverse_eventuallyEq_right
  rw [← he] at hinv
  have hnear := hinv.comp_tendsto hc.contMDiffAt.continuousAt.tendsto
  have hneg : ∀ᶠ y : ConnectedSumQuotient.CollarDomain in 𝓝 p, (y.2 : ℝ) < 0 :=
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).mem_nhds hp
  filter_upwards [hnear, hneg] with y hy hyt
  let xy : d.toBallChart.interior :=
    ⟨d.toBallChart.radialMap (a.1 y.1) (1 - (y.2 : ℝ))
      ⟨by linarith, by linarith [y.2.2.1]⟩,
      ConnectedSumQuotient.radialMap_mem_interior _ _ (by linarith)⟩
  have hyc : ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 y =
      ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart a.1 xy := by
    rw [ConnectedSumQuotient.collarMap_of_neg _ _ _ _ hyt]
    rfl
  have hxy : hi.localInverse (ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart
      a.1 y) = xy := ConnectedSumQuotient.interiorRight_injective _ _ _ (hy.trans hyc)
  change connectedSumFoldCollar M N Q c d a fL fR y =
    fR (d.toBallChart.interiorToPunctured (hi.localInverse
      (ConnectedSumQuotient.collarMap c.toBallChart d.toBallChart a.1 y)))
  rw [hxy]
  simp only [connectedSumFoldCollar, dite_eq_right (not_le.mpr hyt)]
  rfl

variable
  (q : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) Q.Carrier ∞)
  (aL aR : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  (hangle : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, aR (a.1 z) = aL z)
  (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
  (hq : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ s : ℝ, |s| < 2 * δ → (z, s) ∈ q.source)
  (hL : ∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) (hs : 0 ≤ s) (hlt : s < δ),
    fL (c.toBallChart.radialMap z (1 + s)
      ⟨by linarith, by linarith⟩) = q (aL z, 2 * s))
  (hR : ∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) (hs : 0 ≤ s) (hlt : s < δ),
    fR (d.toBallChart.radialMap z (1 + s)
      ⟨by linarith, by linarith⟩) = q (aR z, -(2 * s)))
  (hsL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (fL ∘ c.toBallChart.interiorToPunctured))
  (hsR : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (fR ∘ d.toBallChart.interiorToPunctured))

include hangle hδ hq hL hR hsL hsR in
theorem connectedSumFoldCollar_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (connectedSumFoldCollar M N Q c d a fL fR) := by
  intro p
  by_cases hp : (p.2 : ℝ) = 0
  · let A := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
      (Units.mk0 (2 : ℝ) (by norm_num))).toDiffeomorph
    have hv := DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℝ))
      ConnectedSumQuotient.collarInterval p.2
    have ht := hv.comp 𝓘(ℝ, ℝ) ℝ (A.isLocalDiffeomorph (p.2 : ℝ))
    have hparam := (aL.isLocalDiffeomorph p.1).prodMap ht
    have hsrc : (aL p.1, 2 * (p.2 : ℝ)) ∈ q.source := by
      apply hq
      simpa only [hp, mul_zero, abs_zero] using (mul_pos (by norm_num : (0 : ℝ) < 2) hδ)
    have hlocal := hparam.comp (𝓡 3) Q.Carrier (q.isLocalDiffeomorphAt _ _ ∞ hsrc)
    apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ hlocal
    have hsmall : ∀ᶠ y : ConnectedSumQuotient.CollarDomain in 𝓝 p, |(y.2 : ℝ)| < δ :=
      (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const).mem_nhds
        (by change |(p.2 : ℝ)| < δ; simpa only [hp, abs_zero] using hδ)
    filter_upwards [hsmall] with y hy
    change connectedSumFoldCollar M N Q c d a fL fR y = q (aL y.1, 2 * (y.2 : ℝ))
    by_cases ht : 0 ≤ (y.2 : ℝ)
    · simp only [connectedSumFoldCollar, dite_eq_left ht]
      exact hL y.1 (y.2 : ℝ) ht ((le_abs_self _).trans_lt hy)
    · have hneg : (y.2 : ℝ) < 0 := lt_of_not_ge ht
      simp only [connectedSumFoldCollar, dite_eq_right ht]
      have h := hR (a.1 y.1) (-(y.2 : ℝ)) (by linarith)
        (by rw [abs_of_neg hneg] at hy; exact hy)
      simpa only [sub_eq_add_neg, hangle, mul_neg, neg_neg] using h
  · rcases lt_or_gt_of_ne hp with hneg | hpos
    · exact foldCollar_local_right M N Q c d a fL fR hsR p hneg
    · exact foldCollar_local_left M N Q c d a fL fR hsL p hpos

end CollarContent

end DifferentialGeometry.Topology.ThreeManifold

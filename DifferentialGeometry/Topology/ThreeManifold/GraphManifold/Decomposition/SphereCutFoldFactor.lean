module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutFoldMap
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutOrientCharts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutOrientCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ConnectedSumFixedFold
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.Manifold.OrientationMap
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Sign

variable (M N Q : ConnectedClosedOrientedManifold.{u} 3)
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold)
  (fL : c.toBallChart.Punctured → Q.Carrier) (fR : d.toBallChart.Punctured → Q.Carrier)
  (hcross : ∀ x y, fL x = fR y ↔ ∃ z,
    c.toBallChart.boundaryMap z = x ∧
      d.toBallChart.boundaryMap (boundaryAttachment.1 z) = y)
  (hiL : Injective fL) (hiR : Injective fR)
  (hcover : ∀ y : Q.Carrier, (∃ x, fL x = y) ∨ ∃ x, fR x = y)
  (hsL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fL ∘ c.toBallChart.interiorToPunctured))
  (hsR : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fR ∘ d.toBallChart.interiorToPunctured))
  (hsC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    (connectedSumFoldCollar M N Q c d boundaryAttachment fL fR))

theorem connectedSumFoldDiffeomorph_right_orientation
    (hF : (connectedSumFoldDiffeomorph M N Q c d boundaryAttachment fL fR hcross
      hiL hiR hcover hsL hsR hsC).preservesOrientation
        (smoothConnectedSum M N c d boundaryAttachment).orientation Q.orientation)
    (y : d.toBallChart.interior) :
    Orientation.map (Fin 3)
      ((hsR y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (N.orientation.orientation y.val) =
          Q.orientation.orientation (fR (d.toBallChart.interiorToPunctured y)) := by
  let S := smoothConnectedSum M N c d boundaryAttachment
  let S' := S.toConnectedClosedOrientedManifold
  let F := connectedSumFoldDiffeomorph M N Q c d boundaryAttachment fL fR hcross
    hiL hiR hcover hsL hsR hsC
  let IR : d.toBallChart.interior → S'.Carrier :=
    ConnectedSumQuotient.interiorRight c.toBallChart d.toBallChart boundaryAttachment.1
  have hIR : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ IR := S.interiorRight_localDiffeomorph
  have hIRo : Orientation.map (Fin 3) ((hIR.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv)
      (N.orientation.orientation y.val) = S'.orientation.orientation (IR y) :=
    S.interiorRight_preserves_orientation y
  let A := (hIR.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
  let B := (F.mfderivToContinuousLinearEquiv (by simp) (IR y)).toLinearEquiv
  let C := ((hsR y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hcomp : (F ∘ IR) = fR ∘ d.toBallChart.interiorToPunctured := by
    funext y
    rfl
  have hlin : A.trans B = C := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 3) (𝓡 3) F (IR y)
      (mfderiv (𝓡 3) (𝓡 3) IR y v) =
        mfderiv (𝓡 3) (𝓡 3) (fR ∘ d.toBallChart.interiorToPunctured) y v
    rw [← mfderiv_comp_apply y
      (F.contMDiff.mdifferentiableAt (by simp))
      (hIR.mdifferentiable (by simp) y)]
    exact congrArg (fun h => mfderiv (𝓡 3) (𝓡 3) h y v) hcomp
  change Orientation.map (Fin 3) C (N.orientation.orientation y.val) = _
  rw [← hlin]
  exact (orientation_map_trans A B _).trans
    ((congrArg (Orientation.map (Fin 3) B) hIRo).trans (hF (IR y)))

include hcross hiL hiR hcover hsC in
theorem false_of_connectedSumFold_mixed
    (x : c.toBallChart.interior)
    (hp : Orientation.map (Fin 3)
      ((hsL x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (M.orientation.orientation x.val) =
          Q.orientation.orientation (fL (c.toBallChart.interiorToPunctured x)))
    (y : d.toBallChart.interior)
    (hn : Orientation.map (Fin 3)
      ((hsR y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (N.orientation.orientation y.val) =
          -Q.orientation.orientation (fR (d.toBallChart.interiorToPunctured y))) : False := by
  have hF := connectedSumFoldDiffeomorph_positive M N Q c d fL fR hcross hiL hiR hcover hsL hsR hsC
    x hp
  have h := connectedSumFoldDiffeomorph_right_orientation M N Q c d fL fR hcross hiL hiR hcover
    hsL hsR hsC hF y
  rw [h] at hn
  exact Module.Ray.ne_neg_self _ hn

end Sign

namespace SphereCutCapped

variable {W : CompactCarrier.{u}} {S : SphereSeam W} {n : ℕ} {E : BoundaryTori W n}
  (X : SphereCutCapped W S E)

theorem coreFold_oriented' {q : X.Q.Carrier}
    (hq : ∃ y, X.capping.core y = q ∧ X.C.model.IsInteriorPoint y) :
    ∃ L : TangentSpace X.Q.model q ≃ₗ[ℝ] TangentSpace W.model (X.coreFold q),
      (∀ v, L v = mfderiv X.Q.model W.model X.coreFold q v) ∧
      Orientation.map (Fin 3) L (X.Q.orientation.orientation q) =
        W.orientation.orientation (X.coreFold q) := by
  obtain ⟨y, rfl, hy⟩ := hq
  exact X.coreFold_oriented hy

theorem mdifferentiableAt_coreFold {q : X.Q.Carrier}
    (hq : ∃ y, X.capping.core y = q ∧ X.C.model.IsInteriorPoint y) :
    MDifferentiableAt X.Q.model W.model X.coreFold q := by
  obtain ⟨y, rfl, hy⟩ := hq
  exact (X.isLocalDiffeomorphAt_coreFold hy).mdifferentiableAt (by simp)

theorem orientation_map_of_eventuallyEq_coreFold [ConnectedSpace W.Carrier]
    (hW : W.model.boundary W.Carrier = ∅) (DQ : X.Q.Components)
    (hQ : ∀ i, (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model.boundary
      (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier = ∅) {p : Fin DQ.count}
    (β : BallChart 3 (𝓡 3) (componentModel X.Q DQ hQ p).Carrier)
    (g : β.interior → (boundaryEmptyClosedModel W hW).Carrier) (x : β.interior)
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x)
    (heq : g =ᶠ[𝓝 x] fun x' => X.coreFold (Subtype.val x'.val))
    (hx : ∃ y, X.capping.core y = Subtype.val x.val ∧ X.C.model.IsInteriorPoint y) :
    Orientation.map (Fin 3) (hg.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      ((componentModel X.Q DQ hQ p).orientation.orientation x.val) =
        (boundaryEmptyClosedModel W hW).orientation.orientation (g x) := by
  let Qp := DifferentialGeometry.Topology.componentCarrier X.Q DQ p
  let _ := boundaryEmptyChartedSpace Qp (hQ p)
  have _ := boundaryEmptyIsManifold Qp (hQ p)
  let bQ : (componentModel X.Q DQ hQ p).Carrier ≃ₘ⟮𝓡 3, X.Q.model⟯ DQ.piece p :=
    (boundaryEmptyDiffeomorph Qp (hQ p)).symm
  have hbQ : bQ.preservesOrientation (componentModel X.Q DQ hQ p).orientation
      (X.Q.orientation.restrictOpen (DQ.piece p)) :=
    boundaryEmptyDiffeomorph_symm_preservesOrientation Qp (hQ p)
  let bW := boundaryEmptyClosedDiffeomorph W hW
  let G : β.interior → (boundaryEmptyClosedModel W hW).Carrier :=
    ⇑bW ∘ X.coreFold ∘ (Subtype.val : DQ.piece p → X.Q.Carrier) ∘ ⇑bQ ∘
      (Subtype.val : β.interior → (componentModel X.Q DQ hQ p).Carrier)
  have hGeq : g =ᶠ[𝓝 x] G := heq
  have h1 := DifferentialGeometry.Topology.Manifold.exists_orientation_map_subtype_val (I := 𝓡 3) β.interior x
    ((componentModel X.Q DQ hQ p).orientation.orientation x.val)
  have h2 := DifferentialGeometry.Topology.Manifold.exists_orientation_map_of_preservesOrientation bQ hbQ x.val
  have h3 := DifferentialGeometry.Topology.Manifold.exists_orientation_map_subtype_val (I := X.Q.model) (DQ.piece p) (bQ x.val)
    (X.Q.orientation.orientation (Subtype.val (bQ x.val)))
  have h4 := X.coreFold_oriented' hx
  have h5 := DifferentialGeometry.Topology.Manifold.exists_orientation_map_of_preservesOrientation bW
    (boundaryEmptyClosedDiffeomorph_preservesOrientation W hW)
    (X.coreFold (Subtype.val x.val))
  have hd1 : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : β.interior → (componentModel X.Q DQ hQ p).Carrier) x :=
    (DifferentialGeometry.hasMFDerivAt_subtype_val β.interior x).mdifferentiableAt
  have hd2 : MDifferentiableAt (𝓡 3) X.Q.model bQ x.val := bQ.mdifferentiable (by simp) x.val
  have hd3 : MDifferentiableAt X.Q.model X.Q.model (Subtype.val : DQ.piece p → X.Q.Carrier)
      (bQ x.val) :=
    (DifferentialGeometry.hasMFDerivAt_subtype_val (DQ.piece p) (bQ x.val)).mdifferentiableAt
  have hd4 := X.mdifferentiableAt_coreFold hx
  have hd5 : MDifferentiableAt W.model (𝓡 3) bW (X.coreFold (Subtype.val x.val)) :=
    bW.mdifferentiable (by simp) _
  have k12 := DifferentialGeometry.Topology.Manifold.exists_orientation_map_comp hd1 hd2 h1 h2
  have k123 := DifferentialGeometry.Topology.Manifold.exists_orientation_map_comp (hd2.comp x hd1) hd3 k12 h3
  have k1234 := DifferentialGeometry.Topology.Manifold.exists_orientation_map_comp (hd3.comp x (hd2.comp x hd1)) hd4 k123 h4
  obtain ⟨L, hL, hoL⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_orientation_map_comp (hd4.comp x (hd3.comp x (hd2.comp x hd1))) hd5 k1234 h5
  have hd : mfderiv (𝓡 3) (𝓡 3) g x = mfderiv (𝓡 3) (𝓡 3) G x := hGeq.mfderiv_eq
  exact DifferentialGeometry.Topology.Manifold.orientation_map_eq_of_point_eq hGeq.self_of_nhds _ L
    (fun v => (congrArg (fun T => T v) hd).trans (hL v).symm) _
    (boundaryEmptyClosedModel W hW).orientation.orientation hoL

end SphereCutCapped

namespace SphereCutCapped

variable {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier] {S : SphereSeam W}
  {E : BoundaryTori W 0} (X : SphereCutCapped W S E)

abbrev targetModel : ConnectedClosedOrientedManifold.{u} 3 :=
  boundaryEmptyClosedModel W X.boundary_eq_empty

variable (DQ : X.Q.Components)
  (hQ : ∀ i, (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model.boundary
    (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier = ∅)

def foldFactor {j : Fin 2}
    (β : BallChart 3 (𝓡 3)
      (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm j))).Carrier) (a : ℝ) :
    β.Punctured → X.targetModel.Carrier :=
  fun x => X.foldMap j a (Subtype.val x.val)

theorem foldFactor_apply {j : Fin 2}
    (β : BallChart 3 (𝓡 3)
      (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm j))).Carrier) (a : ℝ)
    (x : β.Punctured) : X.foldFactor DQ hQ β a x = X.foldMap j a (Subtype.val x.val) := rfl

section Side

variable {DQ hQ} (h2 : DQ.count = 2) {j : Fin 2} {a : ℝ} (ha : 0 < a) (haμ : a ≤ X.shellSlope j)
  {β : BallChart 3 (𝓡 3)
    (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm j))).Carrier}
  {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
  (hβ : ∀ x ∈ Metric.closedBall 0 2,
    (Subtype.val (β.chart x) : X.Q.Carrier) = X.shellChart j (A x))

omit [ConnectedSpace W.Carrier] in
include hβ in
theorem val_notMem_ball (x : β.Punctured) :
    (Subtype.val x.val : X.Q.Carrier) ∉ X.shellChart j '' Metric.ball 0 1 := fun h =>
  x.property ((mem_chart_image_ball_iff_of_isometry hβ (by norm_num)).mpr h)

omit [ConnectedSpace W.Carrier] in
include hβ in
theorem val_notMem_closedBall (x : β.interior) :
    (Subtype.val x.val : X.Q.Carrier) ∉ X.shellChart j '' Metric.closedBall 0 1 := fun h =>
  x.property ((mem_chart_image_closedBall_iff_of_isometry hβ (by norm_num)).mpr h)

include h2 ha haμ hβ in
theorem foldFactor_injective : Injective (X.foldFactor DQ hQ β a) := by
  intro x x' he
  have h := X.foldMap_injOn j ha haμ DQ h2 ⟨(x.val).property, X.val_notMem_ball hβ x⟩
    ⟨(x'.val).property, X.val_notMem_ball hβ x'⟩ he
  exact Subtype.ext (Subtype.ext h)

include h2 ha haμ hβ in
theorem isLocalDiffeomorph_foldFactor :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (X.foldFactor DQ hQ β a ∘ β.interiorToPunctured) := by
  intro x
  let p := X.spherePiece DQ (Fin.cast X.h2.symm j)
  let Qp := DifferentialGeometry.Topology.componentCarrier X.Q DQ p
  let _ := boundaryEmptyChartedSpace Qp (hQ p)
  have _ := boundaryEmptyIsManifold Qp (hQ p)
  let bQ : (componentModel X.Q DQ hQ p).Carrier ≃ₘ⟮𝓡 3, X.Q.model⟯ DQ.piece p :=
    (boundaryEmptyDiffeomorph Qp (hQ p)).symm
  let bW := boundaryEmptyClosedDiffeomorph W X.boundary_eq_empty
  have h1 := DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := 𝓡 3) β.interior x
  have h2' := bQ.isLocalDiffeomorph x.val
  have h3 := DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := X.Q.model) (DQ.piece p)
    (bQ x.val)
  have h4 := X.isLocalDiffeomorphAt_foldMap j ha haμ DQ h2 (bQ x.val).property
    (X.val_notMem_closedBall hβ x)
  have h5 := bW.isLocalDiffeomorph (X.foldMap j a (Subtype.val (bQ x.val)))
  have hc := (((h1.comp _ _ h2').comp _ _ h3).comp _ _ h4).comp _ _ h5
  exact hc

include ha haμ hβ in
theorem foldFactor_radialMap (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {s : ℝ}
    (hs : 0 ≤ s) (hlt : s < 1 / 4) (hr : 1 + s ∈ Icc (1 : ℝ) 2) :
    X.foldFactor DQ hQ β a (β.radialMap z (1 + s) hr) =
      S.collar (ULift.up ⟨A z, by simp⟩, sideSign j * (a * s)) := by
  rw [foldFactor_apply, radialMap_val_of_isometry hβ z (1 + s) hr]
  have h := X.foldMap_smul j ha haμ ⟨A z, by simp⟩ (r := 1 + s) (by linarith) (by linarith)
  rw [show 1 + s - 1 = s by ring, Analysis.smoothStretch_of_le a _ _ (by linarith)] at h
  exact h

include ha haμ hβ in
theorem foldFactor_boundaryMap (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    X.foldFactor DQ hQ β a (β.boundaryMap z) = S.collar (ULift.up ⟨A z, by simp⟩, 0) := by
  rw [foldFactor_apply, boundaryMap_val_of_isometry hβ z]
  exact X.foldMap_unit j ha haμ ⟨A z, by simp⟩

include hβ in
theorem exists_foldFactor_orientation :
    ∃ x : β.interior, ∀ hs : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (X.foldFactor DQ hQ β a ∘ β.interiorToPunctured) x,
      Orientation.map (Fin 3) (hs.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm j))).orientation.orientation
          x.val) =
        X.targetModel.orientation.orientation
          (X.foldFactor DQ hQ β a (β.interiorToPunctured x)) := by
  obtain ⟨q, hq, hq32, hqy⟩ := X.exists_coreFold_point j DQ
  let x₀ : (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm j))).Carrier := ⟨q, hq⟩
  have hx₀ : x₀ ∈ β.interior := fun h =>
    hq32 (image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num))
      ((mem_chart_image_closedBall_iff_of_isometry hβ (by norm_num)).mp h))
  have hcpt : IsCompact (X.shellChart j '' Metric.closedBall 0 (3 / 2)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2)).image_of_continuousOn
      ((X.shellChart j).contMDiffOn.continuousOn.mono
        ((_root_.Metric.closedBall_subset_closedBall (by norm_num)).trans
          (X.closedBall_subset_shellChart_source j)))
  have hcont : Continuous fun x' : β.interior => (Subtype.val x'.val : X.Q.Carrier) :=
    continuous_subtype_val.comp continuous_subtype_val
  have heq : (X.foldFactor DQ hQ β a ∘ β.interiorToPunctured) =ᶠ[𝓝 ⟨x₀, hx₀⟩]
      fun x' => X.coreFold (Subtype.val x'.val) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (hcpt.isClosed.isOpen_compl.mem_nhds hq32)] with x' hx'
    exact X.foldMap_eq_coreFold j hx'
  exact ⟨⟨x₀, hx₀⟩, fun hs =>
    X.orientation_map_of_eventuallyEq_coreFold X.boundary_eq_empty DQ hQ β _ _ hs heq hqy⟩

end Side

section TwoSides

variable {DQ hQ} (h2 : DQ.count = 2) {a : ℝ} (ha : 0 < a) (ha0 : a ≤ X.shellSlope 0)
  (ha1 : a ≤ X.shellSlope 1)
  {βL : BallChart 3 (𝓡 3)
    (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm 0))).Carrier}
  {βR : BallChart 3 (𝓡 3)
    (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm 1))).Carrier}
  (hβL : ∀ x ∈ Metric.closedBall 0 2, (Subtype.val (βL.chart x) : X.Q.Carrier) =
    X.shellChart 0 (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) x))
  (hβR : ∀ x ∈ Metric.closedBall 0 2, (Subtype.val (βR.chart x) : X.Q.Carrier) =
    X.shellChart 1 (LinearIsometryEquiv.neg ℝ x))

include h2 ha ha0 ha1 hβL hβR in
variable {X} in
theorem foldFactor_cross {x : βL.Punctured} {y : βR.Punctured} :
    X.foldFactor DQ hQ βL a x = X.foldFactor DQ hQ βR a y ↔
      ∃ z, βL.boundaryMap z = x ∧ βR.boundaryMap (boundaryAttachment.1 z) = y := by
  refine (foldMap_cross (X := X) DQ h2 ha ha0 ha1 x.val.property
    (X.val_notMem_ball hβL x) y.val.property (X.val_notMem_ball hβR y)).trans ?_
  have hR : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Subtype.val (βR.boundaryMap (boundaryAttachment.1 z)).val : X.Q.Carrier) =
        X.shellChart 1 (z : EuclideanSpace ℝ (Fin 3)) := by
    intro z
    rw [boundaryMap_val_of_isometry hβR]
    congr 1
    change -(-(z : EuclideanSpace ℝ (Fin 3))) = z
    rw [neg_neg]
  constructor
  · rintro ⟨z, hx, hy⟩
    refine ⟨z, Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩
    · rw [boundaryMap_val_of_isometry hβL z]
      exact hx.symm
    · rw [hR z]
      exact hy.symm
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨z, boundaryMap_val_of_isometry hβL z, hR z⟩

include ha ha0 ha1 hβL hβR in
theorem foldFactor_cover : ∀ w : X.targetModel.Carrier,
    (∃ x, X.foldFactor DQ hQ βL a x = w) ∨ ∃ x, X.foldFactor DQ hQ βR a x = w := by
  intro w
  rcases X.foldMap_cover DQ ha ha0 ha1 w with ⟨x, ⟨hx, hxb⟩, he⟩ | ⟨x, ⟨hx, hxb⟩, he⟩
  · exact Or.inl ⟨⟨⟨x, hx⟩, fun h =>
      hxb ((mem_chart_image_ball_iff_of_isometry hβL (by norm_num)).mp h)⟩, he⟩
  · exact Or.inr ⟨⟨⟨x, hx⟩, fun h =>
      hxb ((mem_chart_image_ball_iff_of_isometry hβR (by norm_num)).mp h)⟩, he⟩

end TwoSides

def foldCollarChart (a : ℝ) (ha : 0 < a) :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) X.targetModel.Carrier ∞ :=
  (((uliftDiffeomorph (I := 𝓡 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      _ ≃ₘ⟮𝓡 2, 𝓡 2⟯ ClosureSphere.{u}).prodCongr
    (shellAffine (a / 2) (a / 2) (by linarith))).toPartialDiffeomorph).trans
    (S.collar.trans (boundaryEmptyClosedDiffeomorph W X.boundary_eq_empty).toPartialDiffeomorph)

theorem foldCollarChart_apply {a : ℝ} (ha : 0 < a)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u : ℝ) :
    X.foldCollarChart a ha (z, u) = S.collar (ULift.up z, a / 2 * u) := by
  change S.collar (ULift.up z, a / 2 + a / 2 * (u - 1)) = _
  congr 2
  ring

theorem mem_foldCollarChart_source {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {u : ℝ} (hu : |u| < 1 / 2) :
    (z, u) ∈ (X.foldCollarChart a ha).source := by
  refine ⟨mem_univ _, ?_, mem_univ _⟩
  change (ULift.up z, a / 2 + a / 2 * (u - 1)) ∈ S.collar.source
  rw [S.source_eq]
  refine ⟨mem_univ _, ?_⟩
  have h1 := abs_lt.mp hu
  constructor <;> nlinarith

section Collars

variable {DQ hQ} {a : ℝ} (ha : 0 < a) (ha0 : a ≤ X.shellSlope 0) (ha1 : a ≤ X.shellSlope 1)
  {βL : BallChart 3 (𝓡 3)
    (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm 0))).Carrier}
  {βR : BallChart 3 (𝓡 3)
    (componentModel X.Q DQ hQ (X.spherePiece DQ (Fin.cast X.h2.symm 1))).Carrier}

include ha0 in
theorem foldFactor_left_collar
    (hβL : ∀ x ∈ Metric.closedBall 0 2, (Subtype.val (βL.chart x) : X.Q.Carrier) =
      X.shellChart 0 (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) x))
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) (hs : 0 ≤ s) (hlt : s < 1 / 4) :
    X.foldFactor DQ hQ βL a (βL.radialMap z (1 + s) ⟨by linarith, by linarith⟩) =
      X.foldCollarChart a ha (Diffeomorph.refl (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ z, 2 * s) := by
  refine (X.foldFactor_radialMap ha ha0 hβL z hs hlt _).trans
    (Eq.trans ?_ (X.foldCollarChart_apply ha _ _).symm)
  change S.collar (ULift.up z, sideSign 0 * (a * s)) = S.collar (ULift.up z, a / 2 * (2 * s))
  congr 2
  simp only [sideSign, Fin.val_zero, ite_true]
  ring

include ha1 in
theorem foldFactor_right_collar
    (hβR : ∀ x ∈ Metric.closedBall 0 2, (Subtype.val (βR.chart x) : X.Q.Carrier) =
      X.shellChart 1 (LinearIsometryEquiv.neg ℝ x))
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (s : ℝ) (hs : 0 ≤ s) (hlt : s < 1 / 4) :
    X.foldFactor DQ hQ βR a (βR.radialMap z (1 + s) ⟨by linarith, by linarith⟩) =
      X.foldCollarChart a ha (boundaryAttachment.1 z, -(2 * s)) := by
  refine (X.foldFactor_radialMap ha ha1 hβR z hs hlt _).trans
    (Eq.trans ?_ (X.foldCollarChart_apply ha _ _).symm)
  change S.collar (ULift.up ⟨-(z : EuclideanSpace ℝ (Fin 3)), _⟩, sideSign 1 * (a * s)) =
    S.collar (ULift.up (boundaryAttachment.1 z), a / 2 * -(2 * s))
  congr 2
  simp only [sideSign, Fin.val_one, one_ne_zero, ite_false]
  ring

end Collars

end SphereCutCapped

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

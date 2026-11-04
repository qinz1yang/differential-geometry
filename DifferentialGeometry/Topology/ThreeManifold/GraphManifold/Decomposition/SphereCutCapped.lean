module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Seams
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapCapping
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def PreservesOrientationAt {X Y : CompactCarrier.{u}} (f : X.Carrier → Y.Carrier)
    (x : X.Carrier) : Prop :=
  ∃ L : TangentSpace X.model x ≃ₗ[ℝ] TangentSpace Y.model (f x),
    (∀ v, L v = mfderiv X.model Y.model f x v) ∧
    Orientation.map (Fin 3) L (X.orientation.orientation x) = Y.orientation.orientation (f x)

structure SphereCutCapped (W : CompactCarrier.{u}) (S : SphereSeam W) {n : ℕ}
    (E : BoundaryTori W n) where
  C : CompactCarrier.{u}
  B : MixedBoundaryCertificate C
  hn : B.torusCount = n
  h2 : B.sphereCount = 2
  fold : C.Carrier → W.Carrier
  kind : C.kind = .withBoundary
  smooth : ContMDiff C.model W.model ∞ fold
  surjective : Surjective fold
  oriented : ∀ x, PreservesOrientationAt (X := C) (Y := W) fold x
  tori : ∀ i p, p ∈ halfCollarSource →
    fold (B.tori.collar (Fin.cast hn.symm i) p) = E.collar i p
  spheres : ∀ i z s (hs0 : 0 ≤ s), s < 1 →
    fold (B.sphere (Fin.cast h2.symm i) (z, halfSpacePoint s hs0)) =
      S.collar (z, if i.val = 0 then s else -s)
  fold_eq : ∀ {x y}, fold x = fold y → x = y ∨ ∃ z,
    (x = B.sphere (Fin.cast h2.symm 0) (z, halfZero) ∧
      y = B.sphere (Fin.cast h2.symm 1) (z, halfZero)) ∨
    (x = B.sphere (Fin.cast h2.symm 1) (z, halfZero) ∧
      y = B.sphere (Fin.cast h2.symm 0) (z, halfZero))
  Q : CompactCarrier.{u}
  capping : RelativeSphereCapping C Q B

theorem exists_sphereCutCapped (W : CompactCarrier.{u}) (S : SphereSeam W) {n : ℕ}
    (E : BoundaryTori W n) (hE : W.model.boundary W.Carrier = E.image)
    (havoid : ∀ i, Disjoint (E.collar i).target S.collar.target) :
    Nonempty (SphereCutCapped W S E) := by
  obtain ⟨C, B, hn, h2, fold, hk, hsm, hsurj, ho, ht, hf, hrel, -⟩ :=
    exists_sphereCutCarrier W S.collar S.source_eq S.target_interior E hE havoid
  obtain ⟨Q, ⟨K⟩⟩ := exists_relativeSphereCapping C B
  exact ⟨⟨C, B, hn, h2, fold, hk, hsm, hsurj, ho, ht, hf, fun {x y} h => (hrel x y).mp h, Q, K⟩⟩

theorem SphereCutCapped.fold_eq_iff {W : CompactCarrier.{u}} {S : SphereSeam W} {n : ℕ}
    {E : BoundaryTori W n} {X : SphereCutCapped W S E} {x y : X.C.Carrier} :
    X.fold x = X.fold y ↔ x = y ∨ ∃ z,
      (x = X.B.sphere (Fin.cast X.h2.symm 0) (z, halfZero) ∧
        y = X.B.sphere (Fin.cast X.h2.symm 1) (z, halfZero)) ∨
      (x = X.B.sphere (Fin.cast X.h2.symm 1) (z, halfZero) ∧
        y = X.B.sphere (Fin.cast X.h2.symm 0) (z, halfZero)) := by
  refine ⟨X.fold_eq, ?_⟩
  have h0 : ∀ z, X.fold (X.B.sphere (Fin.cast X.h2.symm 0) (z, halfZero)) = S.collar (z, 0) := by
    intro z
    rw [show halfZero = halfSpacePoint 0 le_rfl from rfl, X.spheres 0 z 0 le_rfl zero_lt_one]
    simp
  have h1 : ∀ z, X.fold (X.B.sphere (Fin.cast X.h2.symm 1) (z, halfZero)) = S.collar (z, 0) := by
    intro z
    rw [show halfZero = halfSpacePoint 0 le_rfl from rfl, X.spheres 1 z 0 le_rfl zero_lt_one]
    simp
  rintro (rfl | ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
  · rfl
  · rw [h0, h1]
  · rw [h0, h1]

theorem closedCell_three_connectedSpace : ConnectedSpace (ClosedCell 3) := by
  have hset : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext x
    simp
  have hc : IsConnected {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} := by
    rw [hset]
    exact (convex_closedBall 0 1).isConnected (Metric.nonempty_closedBall.mpr zero_le_one)
  exact isConnected_iff_connectedSpace.mp hc

theorem exists_mem_componentsPiece {Q : CompactCarrier.{u}} (DQ : Q.Components)
    (x : Q.Carrier) : ∃ i, x ∈ DQ.piece i :=
  mem_iUnion.mp (DQ.covers ▸ mem_univ x)

theorem isClopen_componentsPiece {Q : CompactCarrier.{u}} (DQ : Q.Components)
    (i : Fin DQ.count) : IsClopen (DQ.piece i : Set Q.Carrier) :=
  ⟨DQ.closed i, (DQ.piece i).isOpen⟩

namespace SphereCutCapped

variable {W : CompactCarrier.{u}} {S : SphereSeam W} {n : ℕ} {E : BoundaryTori W n}
  (X : SphereCutCapped W S E)

def spherePiece (DQ : X.Q.Components) (j : Fin X.B.sphereCount) : Fin DQ.count :=
  (exists_mem_componentsPiece DQ (X.capping.core (X.B.sphereMap j
    (@Nonempty.some _ (@ConnectedSpace.toNonempty _ _ (PathConnectedSpace.connectedSpace : ConnectedSpace ClosureSphere.{u})))))).choose

theorem sphere_mem_spherePiece (DQ : X.Q.Components) (j : Fin X.B.sphereCount)
    (z : ClosureSphere.{u}) :
    X.capping.core (X.B.sphere j (z, halfZero)) ∈ DQ.piece (X.spherePiece DQ j) := by
  have := (PathConnectedSpace.connectedSpace : ConnectedSpace ClosureSphere.{u})
  let z₀ : ClosureSphere.{u} :=
    @Nonempty.some _ (@ConnectedSpace.toNonempty _ _ (PathConnectedSpace.connectedSpace : ConnectedSpace ClosureSphere.{u}))
  have h₀ : X.capping.core (X.B.sphereMap j z₀) ∈ DQ.piece (X.spherePiece DQ j) :=
    (exists_mem_componentsPiece DQ (X.capping.core (X.B.sphereMap j z₀))).choose_spec
  have hconn : IsConnected (range fun w => X.capping.core (X.B.sphereMap j w)) :=
    isConnected_range (X.capping.core.continuous.comp (X.B.sphereMap j).continuous)
  have hsub := hconn.isPreconnected.subset_isClopen (isClopen_componentsPiece DQ (X.spherePiece DQ j))
    ⟨_, ⟨z₀, rfl⟩, h₀⟩
  exact hsub ⟨z, rfl⟩

theorem spherePiece_surjective [ConnectedSpace W.Carrier] (DQ : X.Q.Components) :
    Surjective (X.spherePiece DQ) := by
  have := (PathConnectedSpace.connectedSpace : ConnectedSpace ClosureSphere.{u})
  have := closedCell_three_connectedSpace
  intro i
  by_contra hmiss'
  have hmiss : ∀ j, X.spherePiece DQ j ≠ i := fun j hj => hmiss' ⟨j, hj⟩
  let U : Set X.C.Carrier := X.capping.core ⁻¹' (DQ.piece i)
  have hUclopen : IsClopen U := (isClopen_componentsPiece DQ i).preimage X.capping.core.continuous
  have hnot : ∀ j z, X.capping.core (X.B.sphere j (z, halfZero)) ∉ DQ.piece i := by
    intro j z hz
    exact Set.disjoint_left.mp (DQ.disjoint (hmiss j)) (X.sphere_mem_spherePiece DQ j z) hz
  have hsep : ∀ x ∈ U, ∀ y, X.fold x = X.fold y → y ∈ U := by
    intro x hx y hxy
    rcases X.fold_eq hxy with rfl | ⟨z, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact hx
    · exact (hnot _ z hx).elim
    · exact (hnot _ z hx).elim
  have hcont : Continuous X.fold := X.smooth.continuous
  have hAc : IsClosed (X.fold '' U) :=
    (hUclopen.isClosed.isCompact.image hcont).isClosed
  have hBc : IsClosed (X.fold '' Uᶜ) :=
    (hUclopen.isOpen.isClosed_compl.isCompact.image hcont).isClosed
  have hAB : X.fold '' U = (X.fold '' Uᶜ)ᶜ := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact hy (hsep x hx y hyx.symm)
    · intro hw
      obtain ⟨y, rfl⟩ := X.surjective w
      by_cases hy : y ∈ U
      · exact ⟨y, hy, rfl⟩
      · exact (hw ⟨y, hy, rfl⟩).elim
  have hAo : IsOpen (X.fold '' U) := by
    rw [hAB]
    exact hBc.isOpen_compl
  let z₀ : ClosureSphere.{u} :=
    @Nonempty.some _ (@ConnectedSpace.toNonempty _ _ (PathConnectedSpace.connectedSpace : ConnectedSpace ClosureSphere.{u}))
  let j₀ : Fin X.B.sphereCount := Fin.cast X.h2.symm 0
  rcases isClopen_iff.mp ⟨hAc, hAo⟩ with hA | hA
  · have hU : U = ∅ := image_eq_empty.mp hA
    obtain ⟨⟨x, hx⟩⟩ := (DQ.connected i).toNonempty
    rcases X.capping.every_point x with ⟨y, rfl⟩ | ⟨j, y, rfl⟩
    · have hy : y ∈ U := hx
      rw [hU] at hy
      exact hy
    · have hconn : IsConnected (range (X.capping.cap j)) :=
        isConnected_range (X.capping.cap j).continuous
      have hsub := hconn.isPreconnected.subset_isClopen (isClopen_componentsPiece DQ i) ⟨_, ⟨y, rfl⟩, hx⟩
      have hb : X.capping.cap j (closureSphereToBall z₀) ∈ DQ.piece i := hsub ⟨_, rfl⟩
      rw [X.capping.boundary_eq] at hb
      exact hnot j _ hb
  · have hx₁ : X.fold (X.B.sphere j₀ (z₀, halfZero)) ∈ X.fold '' U := by
      rw [hA]
      exact mem_univ _
    rw [hAB] at hx₁
    exact hx₁ ⟨_, hnot j₀ z₀, rfl⟩

theorem components_count_le [ConnectedSpace W.Carrier] (DQ : X.Q.Components) :
    DQ.count ≤ 2 := by
  have h := Fintype.card_le_of_surjective (X.spherePiece DQ) (X.spherePiece_surjective DQ)
  simp only [Fintype.card_fin] at h
  exact X.h2 ▸ h

end SphereCutCapped

theorem SphereCutCapped.components_count {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier]
    {S : SphereSeam W} {n : ℕ} {E : BoundaryTori W n} (X : SphereCutCapped W S E)
    (DQ : X.Q.Components) : DQ.count = 1 ∨ DQ.count = 2 := by
  have hle := X.components_count_le DQ
  have hpos := DQ.count_pos
  omega

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

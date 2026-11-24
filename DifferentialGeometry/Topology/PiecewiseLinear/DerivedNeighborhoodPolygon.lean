/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.CocycleMonodromy
public import DifferentialGeometry.Topology.PiecewiseLinear.CoveringOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexOrientationCocycle
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonNeighborhoodOrientation
public import DifferentialGeometry.Topology.FundamentalGroup.LoopPower
public import DifferentialGeometry.Topology.PiecewiseLinear.WalkArcPath
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonCircleParametrization
public import DifferentialGeometry.Topology.Homotopy.DeformationRetractLoopPower
public import DifferentialGeometry.Topology.Homology.BettiNumber
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
public import DifferentialGeometry.Topology.PiecewiseLinear.EulerPolyhedra
public import DifferentialGeometry.Topology.PiecewiseLinear.BallIntersectionBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodCycle
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricConnectivity

@[expose] public section

section AmbientPolygonOrientation

namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : Geometry.SimplicialComplex ℝ E}

open Classical in
def edgeGraphHom (hLK : L.faces ⊆ K.faces) :
    SimplicialComplex.edgeGraph L →g SimplicialComplex.edgeGraph K where
  toFun v := ⟨(v : E), hLK v.2⟩
  map_rel' h :=
    ⟨fun he => h.1 (Subtype.ext (congrArg (fun z : K.vertices => (z : E)) he)), hLK h.2⟩

open Classical in
theorem edgeGraphHom_apply (hLK : L.faces ⊆ K.faces) (v : L.vertices) :
    ((edgeGraphHom hLK v : K.vertices) : E) = (v : E) := rfl

open Classical in
theorem walkMonodromy_ofLe (ε : SimplicialBoolCocycle K) (hLK : L.faces ⊆ K.faces)
    {u w : L.vertices} (p : (SimplicialComplex.edgeGraph L).Walk u w) :
    (ε.ofLe hLK).walkMonodromy p = ε.walkMonodromy (p.map (edgeGraphHom hLK)) := by
  induction p with
  | nil => rw [Walk.map_nil, (ε.ofLe hLK).walkMonodromy_nil, ε.walkMonodromy_nil]
  | cons h q ih =>
      rw [Walk.map_cons, (ε.ofLe hLK).walkMonodromy_cons, ε.walkMonodromy_cons, ih]
      rfl

variable [FiniteDimensional ℝ E] [Finite K.faces] [Finite L.faces] {n : ℕ}

open Classical in
theorem isOrientable_of_ambient_nullHomotopic_polygon (hLK : L.faces ⊆ K.faces)
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Preconnected)
    {v₀ : (barycentricSubdivision L).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀)
    (hgen : ∀ (u : (barycentricSubdivision L).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk u u),
      ((orientationCocycle hK o).ofLe
          (barycentricSubdivision_faces_subset hLK)).walkMonodromy p = 0 ∨
        ((orientationCocycle hK o).ofLe
            (barycentricSubdivision_faces_subset hLK)).walkMonodromy p =
          ((orientationCocycle hK o).ofLe
            (barycentricSubdivision_faces_subset hLK)).walkMonodromy γ)
    (hnull : (walkPath (γ.map (edgeGraphHom (barycentricSubdivision_faces_subset hLK)))).Homotopic
      (Path.refl (vertexPoint (barycentricSubdivision K)
        (edgeGraphHom (barycentricSubdivision_faces_subset hLK) v₀)))) :
    IsOrientable n L := by
  refine isOrientable_of_isCoboundary_ofLe hLK hK hL o ?_
  refine ((orientationCocycle hK o).ofLe
    (barycentricSubdivision_faces_subset hLK)).isCoboundary_of_walkMonodromy_generated
      hconn γ hgen ?_
  rw [walkMonodromy_ofLe]
  exact (orientationCocycle hK o).walkMonodromy_eq_zero_of_homotopic_refl _ hnull

end DifferentialGeometry.Topology.PiecewiseLinear

end AmbientPolygonOrientation

section SimplicialWalkHomotopy

namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
inductive SimplicialHomotopic (K : Geometry.SimplicialComplex ℝ E) :
    ∀ {u w : K.vertices}, (SimplicialComplex.edgeGraph K).Walk u w →
      (SimplicialComplex.edgeGraph K).Walk u w → Prop
  | refl {u w : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u w) :
      SimplicialHomotopic K p p
  | symm {u w : K.vertices} {p q : (SimplicialComplex.edgeGraph K).Walk u w} :
      SimplicialHomotopic K p q → SimplicialHomotopic K q p
  | trans {u w : K.vertices} {p q r : (SimplicialComplex.edgeGraph K).Walk u w} :
      SimplicialHomotopic K p q → SimplicialHomotopic K q r → SimplicialHomotopic K p r
  | cons {u v w : K.vertices} (h : (SimplicialComplex.edgeGraph K).Adj u v)
      {p q : (SimplicialComplex.edgeGraph K).Walk v w} :
      SimplicialHomotopic K p q →
        SimplicialHomotopic K (Walk.cons h p) (Walk.cons h q)
  | backtrack {u v w : K.vertices} (h : (SimplicialComplex.edgeGraph K).Adj u v)
      (p : (SimplicialComplex.edgeGraph K).Walk u w) :
      SimplicialHomotopic K (Walk.cons h (Walk.cons h.symm p)) p
  | triangle {u v w x : K.vertices} (huv : (SimplicialComplex.edgeGraph K).Adj u v)
      (hvw : (SimplicialComplex.edgeGraph K).Adj v w)
      (huw : (SimplicialComplex.edgeGraph K).Adj u w)
      (hface : {(u : E), (v : E), (w : E)} ∈ K.faces)
      (p : (SimplicialComplex.edgeGraph K).Walk w x) :
      SimplicialHomotopic K (Walk.cons huv (Walk.cons hvw p)) (Walk.cons huw p)

variable {K : Geometry.SimplicialComplex ℝ E}

namespace SimplicialBoolCocycle

variable (ε : SimplicialBoolCocycle K)

open Classical in
theorem walkMonodromy_eq_of_simplicialHomotopic {u w : K.vertices}
    {p q : (SimplicialComplex.edgeGraph K).Walk u w} (h : SimplicialHomotopic K p q) :
    ε.walkMonodromy p = ε.walkMonodromy q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons hadj _ ih => rw [ε.walkMonodromy_cons, ε.walkMonodromy_cons, ih]
  | backtrack hadj r =>
      rw [ε.walkMonodromy_cons, ε.walkMonodromy_cons, ε.parity_symm_of_adj hadj,
        ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  | triangle huv hvw huw hface r =>
      rw [ε.walkMonodromy_cons, ε.walkMonodromy_cons, ε.walkMonodromy_cons, ← add_assoc,
        ← boolZMod2_xor, ε.cocycle _ _ _ hface]

theorem walkMonodromy_eq_zero_of_simplicialHomotopic_nil {v₀ : K.vertices}
    {γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀}
    (h : SimplicialHomotopic K γ Walk.nil) : ε.walkMonodromy γ = 0 := by
  rw [ε.walkMonodromy_eq_of_simplicialHomotopic h, ε.walkMonodromy_nil]

open Classical in
theorem isCoboundary_of_polygon_contraction
    (hconn : (SimplicialComplex.edgeGraph K).Preconnected) {v₀ : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀)
    (hgen : ∀ (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u),
      ε.walkMonodromy p = 0 ∨ ε.walkMonodromy p = ε.walkMonodromy γ)
    (hcontract : SimplicialHomotopic K γ Walk.nil) : ε.IsCoboundary :=
  ε.isCoboundary_of_walkMonodromy_generated hconn γ hgen
    (ε.walkMonodromy_eq_zero_of_simplicialHomotopic_nil hcontract)

end SimplicialBoolCocycle

variable [FiniteDimensional ℝ E] [Finite K.faces] {n : ℕ}

open Classical in
theorem isOrientable_of_polygon_contraction
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Preconnected)
    {v₀ : (barycentricSubdivision K).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk v₀ v₀)
    (hgen : ∀ (u : (barycentricSubdivision K).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk u u),
      (orientationCocycle hK o).walkMonodromy p = 0 ∨
        (orientationCocycle hK o).walkMonodromy p =
          (orientationCocycle hK o).walkMonodromy γ)
    (hcontract : SimplicialHomotopic (barycentricSubdivision K) γ Walk.nil) :
    IsOrientable n K :=
  isOrientable_of_polygon_walkMonodromy_eq_zero hK o hconn γ hgen
    ((orientationCocycle hK o).walkMonodromy_eq_zero_of_simplicialHomotopic_nil hcontract)

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplicialWalkHomotopy

section WalkMonodromyHomotopy

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Set SimpleGraph

def closedWalkPow {V : Type*} {G : SimpleGraph V} {u : V} (γ : G.Walk u u) :
    ℕ → G.Walk u u
  | 0 => Walk.nil
  | k + 1 => γ.append (closedWalkPow γ k)

def closedWalkZPow {V : Type*} {G : SimpleGraph V} {u : V} (γ : G.Walk u u) : ℤ → G.Walk u u
  | Int.ofNat k => closedWalkPow γ k
  | Int.negSucc k => closedWalkPow γ.reverse (k + 1)

theorem closedWalkZPow_natCast {V : Type*} {G : SimpleGraph V} {u : V} (γ : G.Walk u u) (k : ℕ) :
    closedWalkZPow γ (k : ℤ) = closedWalkPow γ k := rfl

theorem closedWalkZPow_negSucc {V : Type*} {G : SimpleGraph V} {u : V} (γ : G.Walk u u) (k : ℕ) :
    closedWalkZPow γ (Int.negSucc k) = closedWalkPow γ.reverse (k + 1) := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

namespace SimplicialBoolCocycle

variable (ε : SimplicialBoolCocycle K)

theorem walkMonodromy_closedWalkPow {u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk u u) (k : ℕ) :
    ε.walkMonodromy (closedWalkPow γ k) = (k : ZMod 2) * ε.walkMonodromy γ := by
  induction k with
  | zero => rw [closedWalkPow, ε.walkMonodromy_nil, Nat.cast_zero, zero_mul]
  | succ k ih =>
      rw [closedWalkPow, ε.walkMonodromy_append, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]

theorem walkMonodromy_closedWalkZPow {u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk u u) (k : ℤ) :
    ε.walkMonodromy (closedWalkZPow γ k) = (k : ZMod 2) * ε.walkMonodromy γ := by
  cases k with
  | ofNat k =>
      have hk : (Int.ofNat k) = (k : ℤ) := rfl
      rw [hk, closedWalkZPow_natCast, ε.walkMonodromy_closedWalkPow, Int.cast_natCast]
  | negSucc k =>
      rw [closedWalkZPow_negSucc, ε.walkMonodromy_closedWalkPow, ε.walkMonodromy_reverse]
      rw [show ((Int.negSucc k : ℤ) : ZMod 2) = ((k + 1 : ℕ) : ZMod 2) by
        rw [Int.negSucc_eq]
        push_cast
        ring_nf
        exact CharTwo.sub_eq_add _ _]

theorem walkMonodromy_conjugate {u v : K.vertices}
    (q : (SimplicialComplex.edgeGraph K).Walk u v)
    (r : (SimplicialComplex.edgeGraph K).Walk v v) :
    ε.walkMonodromy (q.append (r.append q.reverse)) = ε.walkMonodromy r := by
  rw [ε.walkMonodromy_append, ε.walkMonodromy_append, ε.walkMonodromy_reverse,
    add_comm (ε.walkMonodromy r), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

variable [FiniteDimensional ℝ E] [Finite K.faces]

open Classical in
theorem walkParity_eq_of_homotopic {u w : K.vertices}
    (p q : (SimplicialComplex.edgeGraph K).Walk u w)
    (hpq : (walkPath p).Homotopic (walkPath q)) :
    ε.walkParity p = ε.walkParity q := by
  obtain ⟨Γp, hΓp⟩ := ε.exists_walkLift p false
  obtain ⟨Γq, hΓq⟩ := ε.exists_walkLift q false
  let exp : ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ⟨vertexPoint K u, false⟩
  let eyp0 : ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ⟨vertexPoint K w, Bool.xor false (ε.walkParity p)⟩
  let eyq0 : ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ⟨vertexPoint K w, Bool.xor false (ε.walkParity q)⟩
  let ex : ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {vertexPoint K u} := ⟨exp, rfl⟩
  let eyp : ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {vertexPoint K w} := ⟨eyp0, rfl⟩
  let eyq : ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {vertexPoint K w} := ⟨eyq0, rfl⟩
  let f : C(ε.toBoolCocycle.toFiberBundleCore.TotalSpace, K.space) :=
    ⟨ε.toBoolCocycle.toFiberBundleCore.proj, (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).continuous⟩
  have hmapP : (Path.Homotopic.Quotient.mk Γp).map f =
      Path.Homotopic.Quotient.mk (walkPath p) := by
    rw [← Path.Homotopic.Quotient.mk_map Γp f]
    apply Quotient.sound
    rw [show Γp.map f.continuous = walkPath p by
      ext t
      exact congrArg Subtype.val (hΓp t)]
  have hmapQ : (Path.Homotopic.Quotient.mk Γq).map f =
      Path.Homotopic.Quotient.mk (walkPath q) := by
    rw [← Path.Homotopic.Quotient.mk_map Γq f]
    apply Quotient.sound
    rw [show Γq.map f.continuous = walkPath q by
      ext t
      exact congrArg Subtype.val (hΓq t)]
  have hp : (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).monodromy (Path.Homotopic.Quotient.mk (walkPath p)) ex = eyp := by
    refine (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).monodromy_eq_of_map_eq
      (Γ := Path.Homotopic.Quotient.mk Γp) ?_
    rw [hmapP, Path.Homotopic.Quotient.cast_rfl_rfl]
  have hq : (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).monodromy (Path.Homotopic.Quotient.mk (walkPath q)) ex = eyq := by
    refine (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).monodromy_eq_of_map_eq
      (Γ := Path.Homotopic.Quotient.mk Γq) ?_
    rw [hmapQ, Path.Homotopic.Quotient.cast_rfl_rfl]
  have hclasses : Path.Homotopic.Quotient.mk (walkPath p) =
      Path.Homotopic.Quotient.mk (walkPath q) := Quotient.sound hpq
  have hpoints : eyp = eyq := by
    rw [← hp, ← hq, hclasses]
  simpa [eyp, eyq, eyp0, eyq0] using
    congrArg (fun z : ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {vertexPoint K w} => z.1.2) hpoints

open Classical in
theorem walkMonodromy_eq_of_homotopic {u w : K.vertices}
    (p q : (SimplicialComplex.edgeGraph K).Walk u w)
    (hpq : (walkPath p).Homotopic (walkPath q)) :
    ε.walkMonodromy p = ε.walkMonodromy q := by
  rw [← ε.boolZMod2_walkParity p, ← ε.boolZMod2_walkParity q,
    ε.walkParity_eq_of_homotopic p q hpq]

open Classical in
theorem walkMonodromy_eq_zero_or_eq_of_homotopic_conjugate_zpow {v₀ u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀)
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (q : (SimplicialComplex.edgeGraph K).Walk u v₀) (k : ℤ)
    (hp : (walkPath p).Homotopic
      (walkPath (q.append ((closedWalkZPow γ k).append q.reverse)))) :
    ε.walkMonodromy p = 0 ∨ ε.walkMonodromy p = ε.walkMonodromy γ := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [ε.walkMonodromy_eq_of_homotopic p _ hp, ε.walkMonodromy_conjugate,
    ε.walkMonodromy_closedWalkZPow]
  rcases hx ((k : ZMod 2)) with hk | hk
  · exact Or.inl (by rw [hk, zero_mul])
  · exact Or.inr (by rw [hk, one_mul])

open Classical in
theorem walkMonodromy_eq_zero_or_eq_of_homotopic_conjugate_pow {v₀ u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀)
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (q : (SimplicialComplex.edgeGraph K).Walk u v₀) (k : ℕ)
    (hp : (walkPath p).Homotopic
      (walkPath (q.append ((closedWalkPow γ k).append q.reverse)))) :
    ε.walkMonodromy p = 0 ∨ ε.walkMonodromy p = ε.walkMonodromy γ := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [ε.walkMonodromy_eq_of_homotopic p _ hp, ε.walkMonodromy_conjugate,
    ε.walkMonodromy_closedWalkPow]
  rcases hx (k : ZMod 2) with hk | hk
  · exact Or.inl (by rw [hk, zero_mul])
  · exact Or.inr (by rw [hk, one_mul])

end SimplicialBoolCocycle

end DifferentialGeometry.Topology.PiecewiseLinear

end WalkMonodromyHomotopy

section PolygonGeneratedOrientation

namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

section Simplicial

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Geometry.SimplicialComplex ℝ F}

open Classical in
theorem SimplicialBoolCocycle.walkMonodromy_eq_zero_or_eq_of_simplicialHomotopic_conjugate_zpow
    (ε : SimplicialBoolCocycle M) {v₀ u : M.vertices}
    (γ : (SimplicialComplex.edgeGraph M).Walk v₀ v₀)
    (p : (SimplicialComplex.edgeGraph M).Walk u u)
    (q : (SimplicialComplex.edgeGraph M).Walk u v₀) (k : ℤ)
    (hp : SimplicialHomotopic M p (q.append ((closedWalkZPow γ k).append q.reverse))) :
    ε.walkMonodromy p = 0 ∨ ε.walkMonodromy p = ε.walkMonodromy γ := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [ε.walkMonodromy_eq_of_simplicialHomotopic hp, ε.walkMonodromy_conjugate,
    ε.walkMonodromy_closedWalkZPow]
  rcases hx ((k : ZMod 2)) with hk | hk
  · exact Or.inl (by rw [hk, zero_mul])
  · exact Or.inr (by rw [hk, one_mul])

open Classical in
theorem SimplicialBoolCocycle.walkMonodromy_eq_zero_or_eq_of_simplicialHomotopic_conjugate_pow
    (ε : SimplicialBoolCocycle M) {v₀ u : M.vertices}
    (γ : (SimplicialComplex.edgeGraph M).Walk v₀ v₀)
    (p : (SimplicialComplex.edgeGraph M).Walk u u)
    (q : (SimplicialComplex.edgeGraph M).Walk u v₀) (k : ℕ)
    (hp : SimplicialHomotopic M p (q.append ((closedWalkPow γ k).append q.reverse))) :
    ε.walkMonodromy p = 0 ∨ ε.walkMonodromy p = ε.walkMonodromy γ := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [ε.walkMonodromy_eq_of_simplicialHomotopic hp, ε.walkMonodromy_conjugate,
    ε.walkMonodromy_closedWalkPow]
  rcases hx (k : ZMod 2) with hk | hk
  · exact Or.inl (by rw [hk, zero_mul])
  · exact Or.inr (by rw [hk, one_mul])

end Simplicial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces] {n : ℕ}

open Classical in
def IsGeneratedByPolygon {v₀ : (barycentricSubdivision L).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀) : Prop :=
  ∀ (u : (barycentricSubdivision L).vertices)
    (p : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk u u),
    ∃ (q : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk u v₀) (k : ℤ),
      (walkPath p).Homotopic (walkPath (q.append ((closedWalkZPow γ k).append q.reverse)))

open Classical in
def IsSimpliciallyGeneratedByPolygon {v₀ : (barycentricSubdivision L).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀) : Prop :=
  ∀ (u : (barycentricSubdivision L).vertices)
    (p : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk u u),
    ∃ (q : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk u v₀) (k : ℤ),
      SimplicialHomotopic (barycentricSubdivision L) p
        (q.append ((closedWalkZPow γ k).append q.reverse))

open Classical in
theorem isOrientable_of_ambient_nullHomotopic_generated_polygon (hLK : L.faces ⊆ K.faces)
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Preconnected)
    {v₀ : (barycentricSubdivision L).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀)
    (hgen : IsGeneratedByPolygon γ)
    (hnull : (walkPath (γ.map (edgeGraphHom (barycentricSubdivision_faces_subset hLK)))).Homotopic
      (Path.refl (vertexPoint (barycentricSubdivision K)
        (edgeGraphHom (barycentricSubdivision_faces_subset hLK) v₀)))) :
    IsOrientable n L := by
  refine isOrientable_of_ambient_nullHomotopic_polygon hLK hK hL o hconn γ (fun u p => ?_) hnull
  obtain ⟨q, k, hq⟩ := hgen u p
  exact SimplicialBoolCocycle.walkMonodromy_eq_zero_or_eq_of_homotopic_conjugate_zpow _ γ p q k hq

open Classical in
theorem isOrientable_of_ambient_nullHomotopic_simplicially_generated_polygon
    (hLK : L.faces ⊆ K.faces)
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Preconnected)
    {v₀ : (barycentricSubdivision L).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀)
    (hgen : IsSimpliciallyGeneratedByPolygon γ)
    (hnull : (walkPath (γ.map (edgeGraphHom (barycentricSubdivision_faces_subset hLK)))).Homotopic
      (Path.refl (vertexPoint (barycentricSubdivision K)
        (edgeGraphHom (barycentricSubdivision_faces_subset hLK) v₀)))) :
    IsOrientable n L := by
  refine isOrientable_of_ambient_nullHomotopic_polygon hLK hK hL o hconn γ (fun u p => ?_) hnull
  obtain ⟨q, k, hq⟩ := hgen u p
  exact SimplicialBoolCocycle.walkMonodromy_eq_zero_or_eq_of_simplicialHomotopic_conjugate_zpow
    _ γ p q k hq

end DifferentialGeometry.Topology.PiecewiseLinear

end PolygonGeneratedOrientation

section WalkPathConcatenation

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Set SimpleGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

open Classical in
theorem edgePath_symm {a b : K.vertices} (hab : (SimplicialComplex.edgeGraph K).Adj a b) :
    edgePath hab.symm = (edgePath hab).symm := by
  refine Path.ext (funext fun t => Subtype.ext ?_)
  have h1 : ((edgePath hab.symm t : K.space) : E) =
      (1 - (t : ℝ)) • (b : E) + (t : ℝ) • (a : E) := edgePath_apply hab.symm t
  have h2 : (((edgePath hab).symm t : K.space) : E) =
      (1 - ((unitInterval.symm t : unitInterval) : ℝ)) • (a : E) +
        ((unitInterval.symm t : unitInterval) : ℝ) • (b : E) :=
    edgePath_apply hab (unitInterval.symm t)
  rw [h1, h2, unitInterval.coe_symm_eq]
  module

open Classical in
theorem walkPath_append : ∀ {u v w : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u v)
    (q : (SimplicialComplex.edgeGraph K).Walk v w),
    (walkPath (p.append q)).Homotopic ((walkPath p).trans (walkPath q)) := by
  intro u v w p
  induction p with
  | nil => intro q; exact (Path.Homotopic.refl_trans (walkPath q)).symm
  | @cons u v w h p ih =>
      intro q
      exact ((Path.Homotopic.refl (edgePath h)).hcomp (ih q)).trans
        (Path.Homotopic.trans_assoc (edgePath h) (walkPath p) (walkPath q)).symm

open Classical in
theorem walkPath_reverse : ∀ {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v),
    (walkPath p.reverse).Homotopic (walkPath p).symm := by
  intro u v p
  induction p with
  | nil => exact Path.Homotopic.refl _
  | @cons u v w h p ih =>
      rw [Walk.reverse_cons, walkPath_cons, Path.trans_symm]
      refine (walkPath_append p.reverse (Walk.cons h.symm Walk.nil)).trans (ih.hcomp ?_)
      rw [← edgePath_symm]
      exact Path.Homotopic.trans_refl _

open Classical in
theorem walkPath_closedWalkPow {u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk u u) (k : ℕ) :
    (walkPath (closedWalkPow γ k)).Homotopic (loopPow (walkPath γ) k) := by
  induction k with
  | zero => exact Path.Homotopic.refl _
  | succ k ih =>
      exact (walkPath_append γ (closedWalkPow γ k)).trans
        ((Path.Homotopic.refl (walkPath γ)).hcomp ih)

open Classical in
theorem walkPath_closedWalkZPow {u : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk u u) (k : ℤ) :
    (walkPath (closedWalkZPow γ k)).Homotopic (loopZPow (walkPath γ) k) := by
  cases k with
  | ofNat k => exact walkPath_closedWalkPow γ k
  | negSucc k =>
      exact (walkPath_closedWalkPow γ.reverse (k + 1)).trans
        (loopPow_homotopic (walkPath_reverse γ) (k + 1))

theorem quotient_conjugate {X : Type*} [TopologicalSpace X] {a b : X}
    (P : Path.Homotopic.Quotient a a) (R : Path.Homotopic.Quotient a b) :
    R.trans ((R.symm.trans (P.trans R)).trans R.symm) = P := by
  rw [Path.Homotopic.Quotient.trans_assoc R.symm (P.trans R) R.symm,
    ← Path.Homotopic.Quotient.trans_assoc R R.symm ((P.trans R).trans R.symm),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_assoc P R R.symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

theorem homotopic_conjugate {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a a) (r : Path a b) :
    p.Homotopic (r.trans ((r.symm.trans (p.trans r)).trans r.symm)) :=
  Path.Homotopic.Quotient.eq.mp
    (quotient_conjugate (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk r)).symm

open Classical in
theorem exists_zpow_conjugate_homotopic_walkPath
    (hconn : (SimplicialComplex.edgeGraph K).Preconnected) {v₀ : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀)
    (hgen : ∀ ℓ : Path (vertexPoint K v₀) (vertexPoint K v₀),
      ∃ k : ℤ, ℓ.Homotopic (loopZPow (walkPath γ) k))
    (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u) :
    ∃ (q : (SimplicialComplex.edgeGraph K).Walk u v₀) (k : ℤ),
      (walkPath p).Homotopic (walkPath (q.append ((closedWalkZPow γ k).append q.reverse))) := by
  obtain ⟨q⟩ := hconn u v₀
  obtain ⟨k, hk⟩ := hgen ((walkPath q).symm.trans ((walkPath p).trans (walkPath q)))
  refine ⟨q, k, ?_⟩
  have hmid : (((walkPath q).symm.trans ((walkPath p).trans (walkPath q)))).Homotopic
      (walkPath (closedWalkZPow γ k)) := hk.trans (walkPath_closedWalkZPow γ k).symm
  have hkey := (homotopic_conjugate (walkPath p) (walkPath q)).trans
    ((Path.Homotopic.refl (walkPath q)).hcomp
      (hmid.hcomp (Path.Homotopic.refl (walkPath q).symm)))
  refine hkey.trans ?_
  refine (Path.Homotopic.symm ?_)
  exact (walkPath_append q ((closedWalkZPow γ k).append q.reverse)).trans
    ((Path.Homotopic.refl (walkPath q)).hcomp
      ((walkPath_append (closedWalkZPow γ k) q.reverse).trans
        ((Path.Homotopic.refl (walkPath (closedWalkZPow γ k))).hcomp (walkPath_reverse q))))

theorem space_subset_space_of_faces_subset {L : Geometry.SimplicialComplex ℝ E}
    (hLK : L.faces ⊆ K.faces) : L.space ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact Geometry.SimplicialComplex.convexHull_subset_space (hLK hs) hxs

def spaceInclusion {L : Geometry.SimplicialComplex ℝ E} (hLK : L.faces ⊆ K.faces) :
    C(L.space, K.space) :=
  ⟨fun x => ⟨(x : E), space_subset_space_of_faces_subset hLK x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

open Classical in
theorem edgePath_map {L : Geometry.SimplicialComplex ℝ E} (hLK : L.faces ⊆ K.faces)
    {a b : L.vertices} (hab : (SimplicialComplex.edgeGraph L).Adj a b) :
    edgePath ((edgeGraphHom hLK).map_adj hab) =
      (edgePath hab).map (spaceInclusion hLK).continuous := rfl

open Classical in
theorem walkPath_map {L : Geometry.SimplicialComplex ℝ E} (hLK : L.faces ⊆ K.faces) :
    ∀ {u w : L.vertices} (p : (SimplicialComplex.edgeGraph L).Walk u w),
      walkPath (p.map (edgeGraphHom hLK)) = (walkPath p).map (spaceInclusion hLK).continuous := by
  intro u w p
  induction p with
  | nil => rfl
  | @cons u v w h q ih =>
      rw [Walk.map_cons, walkPath_cons, ih, walkPath_cons, Path.map_trans, edgePath_map hLK h]
      rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end WalkPathConcatenation

section PolygonGeneratedFromLoops

namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces] {n : ℕ}

omit [FiniteDimensional ℝ E] [Finite L.faces] in
open Classical in
theorem isGeneratedByPolygon_of_forall_exists_homotopic_loopZPow
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Preconnected)
    {v₀ : (barycentricSubdivision L).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀)
    (hgen : ∀ ℓ : Path (vertexPoint (barycentricSubdivision L) v₀)
        (vertexPoint (barycentricSubdivision L) v₀),
      ∃ k : ℤ, ℓ.Homotopic (loopZPow (walkPath γ) k)) :
    IsGeneratedByPolygon γ :=
  fun u p => exists_zpow_conjugate_homotopic_walkPath hconn γ hgen u p

open Classical in
theorem isOrientable_of_ambient_nullHomotopic_loop_generated_polygon
    (hLK : L.faces ⊆ K.faces)
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Preconnected)
    {v₀ : (barycentricSubdivision L).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀)
    (hgen : ∀ ℓ : Path (vertexPoint (barycentricSubdivision L) v₀)
        (vertexPoint (barycentricSubdivision L) v₀),
      ∃ k : ℤ, ℓ.Homotopic (loopZPow (walkPath γ) k))
    (hnull : (walkPath (γ.map (edgeGraphHom (barycentricSubdivision_faces_subset hLK)))).Homotopic
      (Path.refl (vertexPoint (barycentricSubdivision K)
        (edgeGraphHom (barycentricSubdivision_faces_subset hLK) v₀)))) :
    IsOrientable n L :=
  isOrientable_of_ambient_nullHomotopic_generated_polygon hLK hK hL o hconn γ
    (isGeneratedByPolygon_of_forall_exists_homotopic_loopZPow hconn γ hgen) hnull

open Classical in
theorem exists_isGeneratedByPolygon_of_isCombinatorialManifold_one
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ (v₀ : (barycentricSubdivision L).vertices)
      (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀),
      γ.IsCycle ∧ γ.toSubgraph.verts = Set.univ ∧ IsGeneratedByPolygon γ := by
  have hB : IsCombinatorialManifold 1 (barycentricSubdivision L) := hL.barycentricSubdivision
  have hBconn : IsConnected (barycentricSubdivision L).space :=
    (barycentricSubdivision_isSubdivision L).space_eq.symm ▸ hconn
  obtain ⟨v₀, γ, hcyc, hspan, hgen⟩ := exists_cycle_generating_loops hB hBconn
  exact ⟨v₀, γ, hcyc, hspan,
    isGeneratedByPolygon_of_forall_exists_homotopic_loopZPow
      (edgeGraph_connected_of_isConnected_space _ hBconn).preconnected γ hgen⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end PolygonGeneratedFromLoops

namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph
open DifferentialGeometry.Topology.Homotopy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K P : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite P.faces] {n : ℕ}

omit [FiniteDimensional ℝ E] [Finite K.faces] [Finite P.faces] in
open Classical in
theorem secondDerived_faces_subset_derivedNeighborhood (hPK : P.faces ⊆ K.faces) :
    (secondDerived P).faces ⊆ (derivedNeighborhood K P).faces := by
  rintro u ⟨D, hD, hne, rfl⟩
  exact ⟨D, hD.of_le (barycentricSubdivision_faces_subset hPK), hne,
    fun e he => exists_mem_image_centroid_of_mem_barycentricSubdivision (hD.mem_faces he), rfl⟩

open Classical in
def derivedNeighborhoodSubcomplexHomeomorph (hPK : P.faces ⊆ K.faces) :
    derivedNeighborhoodSubcomplex K P ≃ₜ P.space where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, subcomplex_space_subset_derivedNeighborhood hPK x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [FiniteDimensional ℝ E] [Finite P.faces] in
open Classical in
theorem joinedIn_derivedNeighborhood_subcomplexBarycentricProjection {x : E}
    (hx : x ∈ (derivedNeighborhood K P).space) :
    JoinedIn (derivedNeighborhood K P).space x
      (subcomplexBarycentricProjection (barycentricSubdivision K)
        (barycentricSubdivision P) x) := by
  have hcont : Continuous fun t : unitInterval =>
      subcomplexBarycentricHomotopy (barycentricSubdivision K) (barycentricSubdivision P) t x :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  refine ⟨⟨⟨_, hcont⟩, ?_, ?_⟩,
    fun t => subcomplexBarycentricHomotopy_mem_derivedNeighborhood hx t⟩
  · simp [subcomplexBarycentricHomotopy]
  · simp [subcomplexBarycentricHomotopy]

omit [FiniteDimensional ℝ E] in
open Classical in
theorem isPathConnected_derivedNeighborhood_space (hPK : P.faces ⊆ K.faces)
    (hconn : IsConnected P.space) : IsPathConnected (derivedNeighborhood K P).space := by
  obtain ⟨x₀, hx₀, hjoin⟩ := SimplicialComplex.isPathConnected_geometricSpace P hconn
  refine ⟨x₀, subcomplex_space_subset_derivedNeighborhood hPK hx₀, fun {y} hy => ?_⟩
  exact ((hjoin (subcomplexBarycentricProjection_mem_subcomplex hPK hy)).mono
      (subcomplex_space_subset_derivedNeighborhood hPK)).trans
    (joinedIn_derivedNeighborhood_subcomplexBarycentricProjection hy).symm

omit [FiniteDimensional ℝ E] in
open Classical in
theorem isConnected_derivedNeighborhood_space (hPK : P.faces ⊆ K.faces)
    (hconn : IsConnected P.space) : IsConnected (derivedNeighborhood K P).space :=
  (isPathConnected_derivedNeighborhood_space hPK hconn).isConnected

omit [FiniteDimensional ℝ E] in
open Classical in
theorem isConnected_barycentricSubdivision_derivedNeighborhood_space (hPK : P.faces ⊆ K.faces)
    (hconn : IsConnected P.space) :
    IsConnected (barycentricSubdivision (derivedNeighborhood K P)).space := by
  rw [(barycentricSubdivision_isSubdivision (derivedNeighborhood K P)).space_eq]
  exact isConnected_derivedNeighborhood_space hPK hconn

open Classical in
theorem exists_isGeneratedByPolygon_derivedNeighborhood (hPK : P.faces ⊆ K.faces)
    (hP : IsCombinatorialManifold 1 P) (hconn : IsConnected P.space) :
    ∃ (v₀ : (barycentricSubdivision (secondDerived P)).vertices)
      (γ₀ : (SimplicialComplex.edgeGraph
        (barycentricSubdivision (secondDerived P))).Walk v₀ v₀),
      IsGeneratedByPolygon (γ₀.map (edgeGraphHom (barycentricSubdivision_faces_subset
        (secondDerived_faces_subset_derivedNeighborhood hPK)))) := by
  have hQspace : (barycentricSubdivision (secondDerived P)).space = P.space :=
    (barycentricSubdivision_isSubdivision (secondDerived P)).space_eq.trans
      (secondDerived_isSubdivision P).space_eq
  have hQconn : IsConnected (barycentricSubdivision (secondDerived P)).space := by
    rw [hQspace]; exact hconn
  obtain ⟨v₀, γ₀, -, -, hgen₀⟩ :=
    exists_cycle_generating_loops hP.secondDerived.barycentricSubdivision hQconn
  refine ⟨v₀, γ₀, ?_⟩
  let c₁ : (barycentricSubdivision (secondDerived P)).space ≃ₜ P.space :=
    Homeomorph.setCongr hQspace
  let e := derivedNeighborhoodSubcomplexHomeomorph (K := K) hPK
  let c₂ : (derivedNeighborhood K P).space ≃ₜ
      (barycentricSubdivision (derivedNeighborhood K P)).space :=
    Homeomorph.setCongr (barycentricSubdivision_isSubdivision (derivedNeighborhood K
        P)).space_eq.symm
  have hgen₁ := exists_homotopic_loopZPow_of_homeomorph c₁ hgen₀
  have hgen₂ := exists_homotopic_loopZPow_of_homeomorph e.symm hgen₁
  have hgen₃ := exists_homotopic_loopZPow_of_strongDeformationRetract
    (derivedNeighborhoodStrongDeformationRetract hPK)
    (e.symm (c₁ (vertexPoint (barycentricSubdivision (secondDerived P)) v₀))).2 _ hgen₂
  have hgen₄ := exists_homotopic_loopZPow_of_homeomorph c₂ hgen₃
  have hmapeq : ((((walkPath γ₀).map c₁.continuous).map e.symm.continuous).map
      continuous_subtype_val).map c₂.continuous =
      (walkPath γ₀).map (spaceInclusion (barycentricSubdivision_faces_subset
        (secondDerived_faces_subset_derivedNeighborhood hPK))).continuous :=
    Path.ext (funext fun t => Subtype.ext rfl)
  refine isGeneratedByPolygon_of_forall_exists_homotopic_loopZPow
    (edgeGraph_connected_of_isConnected_space _
      (isConnected_barycentricSubdivision_derivedNeighborhood_space hPK hconn)).preconnected
    _ fun ℓ => ?_
  obtain ⟨k, hk⟩ := hgen₄ ℓ
  refine ⟨k, hk.trans ?_⟩
  rw [walkPath_map, hmapeq]
  exact Path.Homotopic.refl _

open Classical in
theorem isOrientable_derivedNeighborhood_of_ambient_nullHomotopic_polygon
    (hPK : P.faces ⊆ K.faces) (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hP : IsCombinatorialManifold 1 P) (hconn : IsConnected P.space)
    (hnull : ∀ (y : P.space) (ℓ : Path y y),
      (ℓ.map (spaceInclusion hPK).continuous).Homotopic
        (Path.refl (spaceInclusion hPK y))) :
    IsOrientable (n + 1) (derivedNeighborhood K P) := by
  obtain ⟨v₀, γ₀, hgen⟩ := exists_isGeneratedByPolygon_derivedNeighborhood hPK hP hconn
  have hQspace : (barycentricSubdivision (secondDerived P)).space = P.space :=
    (barycentricSubdivision_isSubdivision (secondDerived P)).space_eq.trans
      (secondDerived_isSubdivision P).space_eq
  let c₁ : (barycentricSubdivision (secondDerived P)).space ≃ₜ P.space :=
    Homeomorph.setCongr hQspace
  let c₃ : K.space ≃ₜ (barycentricSubdivision (secondDerived K)).space :=
    Homeomorph.setCongr (((barycentricSubdivision_isSubdivision (secondDerived K)).space_eq.trans
      (secondDerived_isSubdivision K).space_eq)).symm
  refine isOrientable_of_ambient_nullHomotopic_generated_polygon
    (derivedNeighborhood_faces_subset K P) hK.secondDerived (hK.derivedNeighborhood P)
    (fun s hs => Classical.choice (isOrientable_faceStarComplex hK.secondDerived hs))
    (edgeGraph_connected_of_isConnected_space _
      (isConnected_barycentricSubdivision_derivedNeighborhood_space hPK hconn)).preconnected
    _ hgen ?_
  have hnull' := (hnull (c₁ (vertexPoint (barycentricSubdivision (secondDerived P)) v₀))
    ((walkPath γ₀).map c₁.continuous)).map
      (c₃ : C(K.space, (barycentricSubdivision (secondDerived K)).space))
  rw [walkPath_map, walkPath_map]
  exact hnull'

open Classical in
theorem exists_cylindricalDiagram_isOrientable_derivedNeighborhood_of_nullHomotopic_polygon
    (hPK : P.faces ⊆ K.faces) (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hP : IsCombinatorialManifold 1 P) (hconn : IsConnected P.space)
    (hnull : ∀ (y : P.space) (ℓ : Path y y),
      (ℓ.map (spaceInclusion hPK).continuous).Homotopic
        (Path.refl (spaceInclusion hPK y))) :
    IsOrientable 3 (derivedNeighborhood K P) ∧
      ∃ φ : (Fin 3 → ℝ) × ℝ → E,
        IsCylindricalDiagram φ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (derivedNeighborhood K P).space :=
  ⟨isOrientable_derivedNeighborhood_of_ambient_nullHomotopic_polygon hPK hK hP hconn hnull,
    exists_cylindricalDiagram_derivedNeighborhood_circle K P hK hPK hP hconn⟩

end DifferentialGeometry.Topology.PiecewiseLinear

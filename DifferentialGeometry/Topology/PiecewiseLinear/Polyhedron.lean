/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import DifferentialGeometry.Topology.PiecewiseLinear.Groupoid
public import DifferentialGeometry.Topology.Simplex.Coordinates
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricLink

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.Barycentric
public import DifferentialGeometry.Topology.PiecewiseLinear.BranchSignChain
public import DifferentialGeometry.Topology.PiecewiseLinear.Star

@[expose] public section

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsPLHomeomorphOn (f : E → F) (P : Set E) (Q : Set F) : Prop :=
  BijOn f P Q ∧ IsPiecewiseAffineOn f P ∧ IsPiecewiseAffineOn (Function.invFunOn f P) Q

theorem isHPolytope_stdSimplex (ι : Type) [Fintype ι] : IsHPolytope (Convexity.StdSimplex.coordinateSet ℝ ι) := by
  refine ⟨Convexity.StdSimplex.isCompact_coordinateSet ℝ ι, ι ⊕ Bool, inferInstance,
    Sum.elim (fun i => -(LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ))
      (fun b => if b then ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
        else -∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)),
    Sum.elim (fun _ => 0) (fun b => if b then 1 else -1), ?_⟩
  ext x
  simp only [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.neg_apply, LinearMap.proj_apply, Bool.forall_bool, Bool.false_eq_true, ite_false,
    ite_true, LinearMap.sum_apply, neg_le_neg_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun i => by linarith [h0 i], h1.ge, h1.le⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun i => by linarith [h0 i], le_antisymm h2 h1⟩

theorem isPLHomeomorphOn_id_of_isHPolytope {P : Set E} (hP : IsHPolytope P) :
    IsPLHomeomorphOn (id : E → E) P P :=
  ⟨bijOn_id P, isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.id ℝ E) hP,
    (isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.id ℝ E) hP).congr
      fun _ hy => (bijOn_id P).invOn_invFunOn.1 hy⟩

def stdSimplexBoundary (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) ∧ ∃ i, x i = 0}

def IsPLBall (n : ℕ) (P : Set E) : Prop :=
  ∃ f : (Fin (n + 1) → ℝ) → E, IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) P

def IsPLSphere (n : ℕ) (P : Set E) : Prop :=
  ∃ f : (Fin (n + 2) → ℝ) → E, IsPLHomeomorphOn f (stdSimplexBoundary (n + 1)) P

theorem IsPLBall.nonempty {n : ℕ} {P : Set E} (hP : IsPLBall n P) : P.Nonempty := by
  obtain ⟨f, hf⟩ := hP
  exact ⟨f (Pi.single (0 : Fin (n + 1)) 1), hf.1.mapsTo (Convexity.StdSimplex.single_mem_coordinateSet ℝ _)⟩

theorem IsPLSphere.nonempty {n : ℕ} {P : Set E} (hP : IsPLSphere n P) : P.Nonempty := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨f (Pi.single (0 : Fin (n + 2)) 1), hf.1.mapsTo ⟨Convexity.StdSimplex.single_mem_coordinateSet ℝ _, 1, ?_⟩⟩
  simp

theorem isPLBall_stdSimplex (n : ℕ) : IsPLBall n (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :=
  ⟨id, isPLHomeomorphOn_id_of_isHPolytope (isHPolytope_stdSimplex _)⟩

open Classical in
def IsCombinatorialManifold : ℕ → Geometry.SimplicialComplex ℝ E → Prop
  | 0, K => ∀ v, {v} ∈ K.faces → (SimplicialComplex.geometricLink K {v}).faces = ∅
  | n + 1, K => ∀ v, {v} ∈ K.faces → IsPLSphere n (SimplicialComplex.geometricLink K {v}).space

universe u

open Classical in
def CombinatorialManifoldPLStructure (n : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))), Finite K.faces →
    IsCombinatorialManifold n K →
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin n)) K.space,
      letI := C
      HasGroupoid K.space (plGroupoid n) ∧
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) K.space,
        IsPiecewiseAffineOn (fun p => if h : p ∈ K.space then e ⟨p, h⟩ else 0)
          (Subtype.val '' e.source) ∧
        IsPiecewiseAffineOn (fun y => ((e.symm y : K.space) : EuclideanSpace ℝ (Fin N))) e.target

structure PLTriangulation (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] where
  ambientDim : ℕ
  complex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin ambientDim))
  finite_faces : Finite complex.faces
  map : EuclideanSpace ℝ (Fin ambientDim) → X
  bijOn : BijOn map complex.space univ
  continuousOn : ContinuousOn map complex.space
  isPiecewiseAffineOn_chart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (e ∘ map) (complex.space ∩ map ⁻¹' e.source)
  isPiecewiseAffineOn_chart_symm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (Function.invFunOn map complex.space ∘ e.symm) e.target

def PLManifoldTriangulation (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [Nonempty X] (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    letI := C
    ∃ T : PLTriangulation n X, IsCombinatorialManifold n T.complex

end DifferentialGeometry.Topology.PiecewiseLinear

section SimplexBall


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem sum_reindex_of_equiv {α M : Type*} [AddCommMonoid M] {s : Finset α} {n : ℕ}
    (e : Fin n ≃ s) (F : α → M) : ∑ v ∈ s, F v = ∑ i, F (e i) := by
  rw [← Finset.sum_coe_sort s F]
  exact (Fintype.sum_equiv e (fun i => F (e i)) (fun v => F v) fun _ => rfl).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isPLBall_convexHull_of_affineIndependent [FiniteDimensional ℝ E] {n : ℕ} (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = n + 1) :
    IsPLBall n (convexHull ℝ (s : Set E)) := by
  classical
  let e : Fin (n + 1) ≃ s := (Finset.equivFinOfCardEq hcard).symm
  let p : Fin (n + 1) → E := fun i => (e i : E)
  have hp : ∀ i, p i ∈ s := fun i => (e i).2
  have hpe : ∀ i, e.symm ⟨p i, hp i⟩ = i := fun i => by simp [p]
  let A : (Fin (n + 1) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ p
  have hA : ∀ x, A x = ∑ i, x i • p i := fun x => by simp [A, Fintype.linearCombination_apply]
  let wx : (Fin (n + 1) → ℝ) → E → ℝ := fun x v => if h : v ∈ s then x (e.symm ⟨v, h⟩) else 0
  have hwx : ∀ x i, wx x (p i) = x i := fun x i => by simp only [wx, dite_eq_left (hp i), hpe]
  have hwx_sum : ∀ x, ∑ v ∈ s, wx x v = ∑ i, x i := fun x => by
    rw [sum_reindex_of_equiv e]
    exact Finset.sum_congr rfl fun i _ => hwx x i
  have hwx_smul : ∀ x, ∑ v ∈ s, wx x v • v = A x := fun x => by
    rw [sum_reindex_of_equiv e, hA]
    exact Finset.sum_congr rfl fun i _ => by rw [hwx x i]
  let g : E → Fin (n + 1) → ℝ := fun y i => weights s y (p i)
  have hg_mem : ∀ y ∈ convexHull ℝ (s : Set E), g y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) := fun y hy =>
    ⟨fun i => weights_nonneg hy (hp i),
      (sum_reindex_of_equiv e (weights s y)).symm.trans (sum_weights hy)⟩
  have hAg : ∀ y ∈ convexHull ℝ (s : Set E), A (g y) = y := fun y hy => by
    rw [hA]
    exact (sum_reindex_of_equiv e fun v => weights s y v • v).symm.trans (sum_weights_smul hy)
  have hmaps : MapsTo A (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) (convexHull ℝ (s : Set E)) := fun x hx => by
    rw [hA]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1 i) hx.2 fun i _ =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (hp i))
  have hinj : InjOn A (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) := fun x hx x' hx' hxx' => by
    have h := eq_on_of_sum_smul_eq hs ((hwx_sum x).trans hx.2) ((hwx_sum x').trans hx'.2)
      (by rw [hwx_smul x, hwx_smul x', hxx'])
    funext i
    rw [← hwx x i, ← hwx x' i]
    exact h (p i) (hp i)
  have hbij : BijOn A (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) (convexHull ℝ (s : Set E)) :=
    ⟨hmaps, hinj, fun y hy => ⟨g y, hg_mem y hy, hAg y hy⟩⟩
  refine ⟨A, hbij, ?_, ?_⟩
  · exact (isPiecewiseAffineOn_of_affine_of_isHPolytope A.toAffineMap
      (isHPolytope_stdSimplex (Fin (n + 1)))).congr fun _ _ => rfl
  · let q : E → Fin (n + 1) → ℝ := fun v =>
      if h : v ∈ s then Pi.single (e.symm ⟨v, h⟩) (1 : ℝ) else 0
    have hq : ∀ i, q (e i) = Pi.single i 1 := fun i => by
      simp only [q, dite_eq_left (e i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    obtain ⟨B, hB⟩ := exists_affineMap_eqOn hs q
    have hgB : EqOn g B (convexHull ℝ (s : Set E)) := by
      intro y hy
      have hw := sum_weights hy
      have h1 : ∑ v ∈ s, weights s y v • v = s.affineCombination ℝ id (weights s y) :=
        (Finset.affineCombination_eq_linear_combination s id (weights s y) hw).symm
      have h2 : ∑ v ∈ s, weights s y v • B v = s.affineCombination ℝ (B ∘ id) (weights s y) :=
        (Finset.affineCombination_eq_linear_combination s (B ∘ id) (weights s y) hw).symm
      have hBy : B y = ∑ v ∈ s, weights s y v • B v := by
        conv_lhs => rw [← sum_weights_smul hy]
        rw [h1, h2, Finset.map_affineCombination s id (weights s y) hw B]
      rw [hBy, Finset.sum_congr rfl fun v hv => by rw [hB v hv],
        sum_reindex_of_equiv e fun v => weights s y v • q v]
      funext j
      simp only [g, p, Finset.sum_apply, Pi.smul_apply, hq, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hinvOn := hbij.invOn_invFunOn
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope B
      (isHPolytope_convexHull_of_affineIndependent s hs)).congr ?_
    intro y hy
    rw [← hgB hy]
    exact hinj (hbij.surjOn.mapsTo_invFunOn hy) (hg_mem y hy)
      ((hinvOn.2 hy).trans (hAg y hy).symm)

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplexBall

section ArcChartChain


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_arcChartChain_of_imageContract
    (M N : Geometry.SimplicialComplex ℝ E) {n : ℕ} (v : Fin (n + 1) → E)
    (hvertex : ∀ i : Fin (n + 1), ∃ (N₁ : Geometry.SimplicialComplex ℝ (ℝ × ℝ × ℝ))
      (φ : E → ℝ × ℝ × ℝ) (a₁ b₁ : ℝ × ℝ × ℝ) (U₀ : Set E) (V₀ : Set (ℝ × ℝ × ℝ))
      (Ψ : E → ℝ × ℝ × ℝ),
      a₁ ≠ b₁ ∧
      (SimplicialComplex.geometricLink N₁ {φ (v i)}).space ∩
          {x : ℝ × ℝ × ℝ | x.2.2 = (φ (v i)).2.2} = {a₁, b₁} ∧
      (∃ x ∈ (SimplicialComplex.geometricLink N₁ {φ (v i)}).space, (φ (v i)).2.2 < x.2.2) ∧
      (∃ x ∈ (SimplicialComplex.geometricLink N₁ {φ (v i)}).space, x.2.2 < (φ (v i)).2.2) ∧
      IsOpen U₀ ∧ v i ∈ U₀ ∧ IsPLHomeomorphOn Ψ U₀ V₀ ∧ Ψ (v i) = 0 ∧
      ∀ᶠ y in 𝓝 (v i), (y ∈ M.space → (Ψ y).2.1 = 0) ∧ (y ∈ N.space → (Ψ y).2.2 = 0))
    (τ : Fin n → ZMod 2) :
    ∃ (N₁ : Fin (n + 1) → Geometry.SimplicialComplex ℝ (ℝ × ℝ × ℝ))
      (φ : Fin (n + 1) → E → ℝ × ℝ × ℝ) (a₁ b₁ side : Fin (n + 1) → ℝ × ℝ × ℝ)
      (U : Fin (n + 1) → Set E) (V : Fin (n + 1) → Set (ℝ × ℝ × ℝ))
      (Ψ : Fin (n + 1) → E → ℝ × ℝ × ℝ) (ε : Fin (n + 1) → ZMod 2),
      (∀ i, a₁ i ≠ b₁ i) ∧
      (∀ i, (SimplicialComplex.geometricLink (N₁ i) {φ i (v i)}).space ∩
          {x : ℝ × ℝ × ℝ | x.2.2 = (φ i (v i)).2.2} = {a₁ i, b₁ i}) ∧
      (∀ i, side i = if ε i = 0 then a₁ i else b₁ i) ∧
      (∀ i, side i ∈ (SimplicialComplex.geometricLink (N₁ i) {φ i (v i)}).space ∩
          {x : ℝ × ℝ × ℝ | x.2.2 = (φ i (v i)).2.2}) ∧
      (∀ i, IsOpen (U i)) ∧ (∀ i, v i ∈ U i) ∧ (∀ i, IsPLHomeomorphOn (Ψ i) (U i) (V i)) ∧
      (∀ i, Ψ i (v i) = 0) ∧
      (∀ i, ∀ᶠ y in 𝓝 (v i), (y ∈ M.space → (Ψ i y).2.1 = 0) ∧
        (y ∈ N.space → (Ψ i y).2.2 = 0)) ∧
      (∀ i : Fin n, ε i.succ = ε i.castSucc + τ i) := by
  choose N₁ φ a₁ b₁ U V Ψ hne hlevel _hpos _hneg hUopen hvU hPL hΨ0 hnear using hvertex
  obtain ⟨ε, hε⟩ := exists_sideChoice_of_chain τ
  refine ⟨N₁, φ, a₁, b₁, fun i => if ε i = 0 then a₁ i else b₁ i, U, V, Ψ, ε, hne, hlevel,
    fun i => rfl, fun i => ?_, hUopen, hvU, hPL, hΨ0, hnear, hε⟩
  rw [hlevel i]
  change (if ε i = 0 then a₁ i else b₁ i) ∈ ({a₁ i, b₁ i} : Set (ℝ × ℝ × ℝ))
  by_cases hεi : ε i = 0
  · rw [ite_eq_left hεi]
    exact Set.mem_insert_iff.mpr (Or.inl rfl)
  · rw [ite_eq_right hεi]
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))

end DifferentialGeometry.Topology.PiecewiseLinear

end ArcChartChain

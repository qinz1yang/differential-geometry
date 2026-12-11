module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimArcPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimCircle
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.RegularLevelSet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
  {W : CompactCarrier.{0}}

section Free

omit [IsManifold I3 ∞ X] in
theorem exists_freeEndFunction (φ : X ≃ₘ⟮I3, W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {U : Set X} {h : X → ℝ} (hU : IsOpen U)
    (hh : ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ h U)
    (hs : ∀ x ∈ U, Surjective (mfderiv I3 𝓘(ℝ, ℝ) h x)) {A Bf : Set X}
    (hlev : {x | x ∈ U ∧ h x = 0} = Bf) (hside : A ∩ U = {x | x ∈ U ∧ h x ≤ 0}) :
    ∃ (fn : W.Carrier → ℝ) (near : TopologicalSpace.Opens W.Carrier),
      (near : Set W.Carrier) ⊆ W.interior ∧ ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ fn near ∧
      (∀ x ∈ near, fn x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) fn x ≠ 0) ∧
      φ '' Bf = {x | x ∈ near ∧ fn x = 0} ∧
      φ '' A ∩ near = {x | x ∈ near ∧ fn x ≤ 0} := by
  obtain ⟨near, hnear, hsm, hreg, hlev', hside'⟩ :=
    DifferentialGeometry.Geometry.Boundary.exists_regularDefiningFunction_comp_diffeomorph
      φ hW hU hh hs hlev hside
  exact ⟨h ∘ ⇑φ.symm, near, hnear, hsm, hreg, hlev', hside'⟩

end Free

section Arcs

variable {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : GraphManifold.Decomposition.ZeroDomains W} {Cu : GraphManifold.Decomposition.CuspCores W E}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcEnds.exists_of_ends {pieceSet : Set W.Carrier} {slice : Bool → Set W.Carrier}
    (h : ∀ b : Bool, ∃ (k : Option (GraphManifold.Decomposition.NeighbourFace Z Cu)) (fn : W.Carrier → ℝ)
        (near : TopologicalSpace.Opens W.Carrier),
      (∀ F, k = some F → slice b = GraphManifold.Decomposition.neighbourSet F) ∧
      (k = none → (near : Set W.Carrier) ⊆ W.interior) ∧
      (k = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ fn near) ∧
      (k = none → ∀ x ∈ near, fn x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) fn x ≠ 0) ∧
      (k = none → slice b = {x | x ∈ near ∧ fn x = 0}) ∧
      (k = none → pieceSet ∩ near = {x | x ∈ near ∧ fn x ≤ 0})) :
    Nonempty (GraphManifold.Decomposition.ArcEnds Z Cu pieceSet slice) := by
  choose k fn near h1 h2 h3 h4 h5 h6 using h
  exact ⟨{
    kind := k
    fn := fn
    near := near
    shared_eq := fun b F hk => h1 b F hk
    near_interior := fun b hk => h2 b hk
    fn_smooth := fun b hk => h3 b hk
    fn_regular := fun b hk => h4 b hk
    fn_level := fun b hk => h5 b hk
    fn_eq := fun b hk => h6 b hk }⟩

omit [IsManifold I3 ∞ X] in
def _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereArcExit.ofProduct (φ : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier)
    (m : ClosureSphere.{0} × Icc (0 : ℝ) 1 → X)
    (hm : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ m)
    (hmi : ∀ z, Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) m z)) (hinj : Injective m)
    (ends : GraphManifold.Decomposition.ArcEnds Z Cu (range (φ ∘ m)) fun b => range fun z => (φ ∘ m) (z, iccEnd b)) :
    GraphManifold.Decomposition.SphereArcExit Z Cu where
  F := φ ∘ m
  smooth := φ.contMDiff.comp hm
  injective := φ.injective.comp hinj
  fullRank := fun z => (sphereArc_bijective_comp φ hm hmi z).1
  ends := ends

omit [IsManifold I3 ∞ X] in
def _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusArcExit.ofProduct (φ : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier)
    (m : Torus × Icc (0 : ℝ) 1 → X)
    (hm : ContMDiff (torusModel.prod (𝓡∂ 1)) (𝓡 3) ∞ m)
    (hmi : ∀ z, Injective (mfderiv (torusModel.prod (𝓡∂ 1)) (𝓡 3) m z)) (hinj : Injective m)
    (ends : GraphManifold.Decomposition.ArcEnds Z Cu (range (φ ∘ m)) fun b => range fun z => (φ ∘ m) (z, iccEnd b)) :
    GraphManifold.Decomposition.TorusArcExit Z Cu where
  F := φ ∘ m
  smooth := φ.contMDiff.comp hm
  injective := φ.injective.comp hinj
  fullRank := fun z => (torusArc_bijective_comp φ hm hmi z).1
  ends := ends

end Arcs

section Product

open DifferentialGeometry.Topology.Ehresmann

variable {F : Type*} [TopologicalSpace F] {EF HF : Type*} [NormedAddCommGroup EF]
  [NormedSpace ℝ EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [ChartedSpace HF F]
  {ι : Type*} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Bs : Set H}
  {Pr : ProperSmoothSurfaceSubmersion (𝓡 3) X ι Bs} {γ : SmoothEmbeddedBaseArc Bs}

omit [IsManifold I3 ∞ X] in
theorem wholeSurfaceIntervalProduct_range_end
    {F₀ : StandardWholeSurfaceFibre Pr IF F (γ.toFun 0)}
    (Wp : WholeSurfaceIntervalProduct Pr γ F₀) (b : Bool) :
    range (fun z : F => Wp.map (z, iccEnd b)) = Pr.toFun ⁻¹' {γ.toFun (iccEnd b)} := by
  cases b
  · change range (fun x => Wp.map (x, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) = _
    exact (congrArg Set.range (funext Wp.start_eq)).trans F₀.range_eq
  · exact Wp.end_range

omit [IsManifold I3 ∞ X] in
theorem wholeSurfaceIntervalProduct_range_end_comp
    {F₀ : StandardWholeSurfaceFibre Pr IF F (γ.toFun 0)}
    (Wp : WholeSurfaceIntervalProduct Pr γ F₀) (φ : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier)
    (b : Bool) :
    range (fun z : F => (φ ∘ Wp.map) (z, iccEnd b)) =
      φ '' (Pr.toFun ⁻¹' {γ.toFun (iccEnd b)}) := by
  exact (Set.range_comp φ (fun z : F => Wp.map (z, iccEnd b))).trans
    (congrArg (fun s : Set X => φ '' s) (wholeSurfaceIntervalProduct_range_end Wp b))

omit [IsManifold I3 ∞ X] in
theorem wholeSurfaceIntervalProduct_range_comp
    {F₀ : StandardWholeSurfaceFibre Pr IF F (γ.toFun 0)}
    (Wp : WholeSurfaceIntervalProduct Pr γ F₀) (φ : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    range (φ ∘ Wp.map) = φ '' (Pr.toFun ⁻¹' (γ.toFun '' Icc 0 1)) := by
  exact (Set.range_comp φ Wp.map).trans
    (congrArg (fun s : Set X => φ '' s) Wp.range_eq)

end Product

end DifferentialGeometry.Geometry.Collapse

section SlimArcEndsWithNeighbourFacesMoved

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W : CompactCarrier.{0}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : GraphManifold.Decomposition.ZeroDomains W}
  {Cu : GraphManifold.Decomposition.CuspCores W E}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcEnds.exists_of_ends3 {pieceSet : Set W.Carrier}
    {slice : Bool → Set W.Carrier}
    (Q : Bool → Option (GraphManifold.Decomposition.NeighbourFace Z Cu) → (W.Carrier → ℝ) → Prop)
    (h : ∀ b : Bool, ∃ (k : Option (GraphManifold.Decomposition.NeighbourFace Z Cu)) (fn : W.Carrier → ℝ)
        (near : TopologicalSpace.Opens W.Carrier),
      (∀ F, k = some F → slice b = GraphManifold.Decomposition.neighbourSet F) ∧
      (k = none → (near : Set W.Carrier) ⊆ W.interior) ∧
      (k = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ fn near) ∧
      (k = none → ∀ x ∈ near, fn x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) fn x ≠ 0) ∧
      (k = none → slice b = {x | x ∈ near ∧ fn x = 0}) ∧
      (k = none → pieceSet ∩ near = {x | x ∈ near ∧ fn x ≤ 0}) ∧
      Q b k fn) :
    ∃ ends : GraphManifold.Decomposition.ArcEnds Z Cu pieceSet slice, ∀ b, Q b (ends.kind b) (ends.fn b) := by
  choose k fn near h1 h2 h3 h4 h5 h6 h7 using h
  exact ⟨{
    kind := k
    fn := fn
    near := near
    shared_eq := fun b F hk => h1 b F hk
    near_interior := fun b hk => h2 b hk
    fn_smooth := fun b hk => h3 b hk
    fn_regular := fun b hk => h4 b hk
    fn_level := fun b hk => h5 b hk
    fn_eq := fun b hk => h6 b hk }, fun b => h7 b⟩

end DifferentialGeometry.Geometry.Collapse

end SlimArcEndsWithNeighbourFacesMoved

section SlimArcFreeEndsMoved

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
  {W : CompactCarrier.{0}}

section FreeMoved

omit [IsManifold I3 ∞ X] in
theorem exists_freeEnd2 (φ : X ≃ₘ⟮I3, W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {U : Set X} {h : X → ℝ} (hU : IsOpen U)
    (hh : ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ h U)
    (hs : ∀ x ∈ U, Surjective (mfderiv I3 𝓘(ℝ, ℝ) h x)) {A Bf : Set X}
    (hlev : {x | x ∈ U ∧ h x = 0} = Bf) (hside : A ∩ U = {x | x ∈ U ∧ h x ≤ 0}) :
    ∃ near : TopologicalSpace.Opens W.Carrier,
      (near : Set W.Carrier) ⊆ W.interior ∧
      ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (h ∘ φ.symm) near ∧
      (∀ x ∈ near, (h ∘ φ.symm) x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (h ∘ φ.symm) x ≠ 0) ∧
      φ '' Bf = {x | x ∈ near ∧ (h ∘ φ.symm) x = 0} ∧
      φ '' A ∩ near = {x | x ∈ near ∧ (h ∘ φ.symm) x ≤ 0} := by
  exact DifferentialGeometry.Geometry.Boundary.exists_regularDefiningFunction_comp_diffeomorph
    φ hW hU hh hs hlev hside

end FreeMoved

section ArcsMoved

variable {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : GraphManifold.Decomposition.ZeroDomains W} {Cu : GraphManifold.Decomposition.CuspCores W E}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcEnds.exists_of_ends2 {pieceSet : Set W.Carrier}
    {slice : Bool → Set W.Carrier} (Q : Bool → (W.Carrier → ℝ) → Prop)
    (h : ∀ b : Bool, ∃ (k : Option (GraphManifold.Decomposition.NeighbourFace Z Cu)) (fn : W.Carrier → ℝ)
        (near : TopologicalSpace.Opens W.Carrier),
      (∀ F, k = some F → slice b = GraphManifold.Decomposition.neighbourSet F) ∧
      (k = none → (near : Set W.Carrier) ⊆ W.interior) ∧
      (k = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ fn near) ∧
      (k = none → ∀ x ∈ near, fn x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) fn x ≠ 0) ∧
      (k = none → slice b = {x | x ∈ near ∧ fn x = 0}) ∧
      (k = none → pieceSet ∩ near = {x | x ∈ near ∧ fn x ≤ 0}) ∧
      (k = none → Q b fn)) :
    ∃ ends : GraphManifold.Decomposition.ArcEnds Z Cu pieceSet slice, ∀ b, ends.kind b = none → Q b (ends.fn b) := by
  choose k fn near h1 h2 h3 h4 h5 h6 h7 using h
  exact ⟨{
    kind := k
    fn := fn
    near := near
    shared_eq := fun b F hk => h1 b F hk
    near_interior := fun b hk => h2 b hk
    fn_smooth := fun b hk => h3 b hk
    fn_regular := fun b hk => h4 b hk
    fn_level := fun b hk => h5 b hk
    fn_eq := fun b hk => h6 b hk }, fun b hk => h7 b hk⟩

end ArcsMoved

end DifferentialGeometry.Geometry.Collapse

end SlimArcFreeEndsMoved

module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormRP3Pieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusIntervalPiece
public import DifferentialGeometry.Topology.Connected.Products
import all DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section Sphere

local instance instConnectedSpaceClosureSphere : ConnectedSpace ClosureSphere.{u} :=
  have hS : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous

variable {W : CompactCarrier.{u}} (F : ClosureSphere.{u} × Icc (0 : ℝ) 1 → W.Carrier)
  (hF : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) W.model ∞ F)
  (hFb : ∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) W.model F p)) (hFi : Injective F)

def sphereEndSet (b : Bool) : Set (ClosureSphere.{u} × Icc (0 : ℝ) 1) :=
  range fun z => (z, iccEnd b)

theorem mem_sphereEndSet {b : Bool} {p : ClosureSphere.{u} × Icc (0 : ℝ) 1} :
    p ∈ sphereEndSet b ↔ p.2 = iccEnd b := by
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

theorem sphereInterval_boundary_eq :
    (𝓡∂ 3).boundary (sphereIntervalPiece F hF hFb hFi).Piece =
      sphereEndSet false ∪ sphereEndSet true := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h1 := DifferentialGeometry.Manifold.euclideanHalfSpaceProd_boundary
    (ClosureSphere.{u} × Icc (0 : ℝ) 1)
  have h2 : ((𝓡 2).prod (𝓡∂ 1)).boundary (ClosureSphere.{u} × Icc (0 : ℝ) 1) =
      Set.prod univ ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) :=
    ModelWithCorners.boundary_of_boundaryless_left
  refine h1.trans (h2.trans ?_)
  rw [boundary_Icc]
  ext p
  rw [mem_union, mem_sphereEndSet, mem_sphereEndSet]
  have hbot : (⊥ : Icc (0 : ℝ) 1) = iccEnd false := Subtype.ext (by simp [iccEnd])
  have htop : (⊤ : Icc (0 : ℝ) 1) = iccEnd true := Subtype.ext (by simp [iccEnd])
  constructor
  · rintro ⟨-, hp | hp⟩
    · exact Or.inl (hp.trans hbot)
    · exact Or.inr (hp.trans htop)
  · rintro (hp | hp)
    · exact ⟨mem_univ _, Or.inl (hp.trans hbot.symm)⟩
    · exact ⟨mem_univ _, Or.inr (hp.trans htop.symm)⟩

theorem connectedComponentIn_sphereEnd (b : Bool) {x : ClosureSphere.{u} × Icc (0 : ℝ) 1}
    (hx : x ∈ sphereEndSet b) :
    connectedComponentIn (sphereEndSet false ∪ sphereEndSet true) x = sphereEndSet b := by
  have hx2 : x.2 = iccEnd b := mem_sphereEndSet.mp hx
  have hxeq : x = (x.1, iccEnd b) := Prod.ext rfl hx2
  have hset : sphereEndSet false ∪ sphereEndSet true =
      (Set.univ : Set ClosureSphere.{u}) ×ˢ ({iccEnd false, iccEnd true} : Set (Icc (0 : ℝ) 1)) := by
    ext p
    constructor
    · rintro (hp | hp)
      · rcases hp with ⟨z, rfl⟩
        exact Set.mk_mem_prod (mem_univ z) (by simp)
      · rcases hp with ⟨z, rfl⟩
        exact Set.mk_mem_prod (mem_univ z) (by simp)
    · rintro ⟨-, hp⟩
      rcases hp with hp | hp
      · left
        exact ⟨p.1, Prod.ext rfl hp.symm⟩
      · right
        exact ⟨p.1, Prod.ext rfl hp.symm⟩
  rw [hxeq, hset]
  rw [DifferentialGeometry.Topology.connectedComponentIn_prod_of_preconnected
    (A := ClosureSphere.{u}) (B := Icc (0 : ℝ) 1)
    (s := ({iccEnd false, iccEnd true} : Set (Icc (0 : ℝ) 1)))
    (a := x.1) (b := iccEnd b) isPreconnected_univ (by cases b <;> simp)]
  ext p
  constructor
  · rintro ⟨-, hp⟩
    rw [Set.mem_singleton_iff] at hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact Set.mk_mem_prod (mem_univ z) (by simp)

def sphereBasePoint : ClosureSphere.{u} :=
  ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩

theorem sphereEnd_mem_boundary74 (b : Bool) :
    (sphereBasePoint, iccEnd b) ∈ (𝓡∂ 3).boundary (sphereIntervalPiece F hF hFb hFi).Piece := by
  rw [sphereInterval_boundary_eq]
  cases b
  exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]

def sphereIntervalFace (b : Bool) : ModelBoundaryFace (sphereIntervalPiece F hF hFb hFi) :=
  ⟨sphereEndSet b, (sphereBasePoint, iccEnd b), sphereEnd_mem_boundary74 F hF hFb hFi b, by
    rw [sphereInterval_boundary_eq]
    exact (connectedComponentIn_sphereEnd b ⟨_, rfl⟩).symm⟩

theorem sphereIntervalFace_val (b : Bool) :
    (sphereIntervalFace F hF hFb hFi b).1 =
      slimModelEnd (SlimModel.sphereInterval (sphereIntervalPieceDiffeo F hF hFb hFi)) b :=
  rfl

theorem sphereIntervalFace_exhausted (Fc : ModelBoundaryFace (sphereIntervalPiece F hF hFb hFi)) :
    ∃ b, sphereIntervalFace F hF hFb hFi b = Fc := by
  obtain ⟨C, x, hx, rfl⟩ := Fc
  have hx' : x ∈ sphereEndSet false ∪ sphereEndSet true := by
    rw [← sphereInterval_boundary_eq F hF hFb hFi]
    exact hx
  have key : ∀ b, x ∈ sphereEndSet b → ∃ b', sphereIntervalFace F hF hFb hFi b' =
      ⟨connectedComponentIn ((𝓡∂ 3).boundary (sphereIntervalPiece F hF hFb hFi).Piece) x, x, hx,
        rfl⟩ := by
    intro b hb
    refine ⟨b, Subtype.ext ?_⟩
    change sphereEndSet b = connectedComponentIn
      ((𝓡∂ 3).boundary (sphereIntervalPiece F hF hFb hFi).Piece) x
    rw [sphereInterval_boundary_eq]
    exact (connectedComponentIn_sphereEnd b hb).symm
  rcases hx' with h | h
  exacts [key false h, key true h]

theorem image_sphereInterval_end (b : Bool) :
    (sphereIntervalPiece F hF hFb hFi).map ''
        slimModelEnd (SlimModel.sphereInterval (sphereIntervalPieceDiffeo F hF hFb hFi)) b =
      range fun z => F (z, iccEnd b) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

end Sphere

section Torus

variable {W : CompactCarrier.{0}} (F : Torus × Icc (0 : ℝ) 1 → W.Carrier)
  (hF : ContMDiff (torusModel.prod (𝓡∂ 1)) W.model ∞ F)
  (hFb : ∀ p, Bijective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model F p)) (hFi : Injective F)

def torusEndSet (b : Bool) : Set (Torus × Icc (0 : ℝ) 1) :=
  range fun z => (z, iccEnd b)

theorem mem_torusEndSet {b : Bool} {p : Torus × Icc (0 : ℝ) 1} :
    p ∈ torusEndSet b ↔ p.2 = iccEnd b := by
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

theorem torusInterval_boundary_eq :
    (𝓡∂ 3).boundary (torusIntervalPiece F hF hFb hFi).Piece =
      torusEndSet false ∪ torusEndSet true := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h1 : letI := torusIccChartedSpace
      (𝓡∂ 3).boundary (Torus × Icc (0 : ℝ) 1) =
        (torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1) :=
    boundary_transHomeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) torusIccHomeomorph
      torusIccCoordinates torusIccHomeomorph_compat
  have h2 : (torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1) =
      Set.prod univ ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) :=
    ModelWithCorners.boundary_of_boundaryless_left
  refine h1.trans (h2.trans ?_)
  rw [boundary_Icc]
  ext p
  rw [mem_union, mem_torusEndSet, mem_torusEndSet]
  have hbot : (⊥ : Icc (0 : ℝ) 1) = iccEnd false := Subtype.ext (by simp [iccEnd])
  have htop : (⊤ : Icc (0 : ℝ) 1) = iccEnd true := Subtype.ext (by simp [iccEnd])
  constructor
  · rintro ⟨-, hp | hp⟩
    · exact Or.inl (hp.trans hbot)
    · exact Or.inr (hp.trans htop)
  · rintro (hp | hp)
    · exact ⟨mem_univ _, Or.inl (hp.trans hbot.symm)⟩
    · exact ⟨mem_univ _, Or.inr (hp.trans htop.symm)⟩

theorem connectedComponentIn_torusEnd (b : Bool) {x : Torus × Icc (0 : ℝ) 1}
    (hx : x ∈ torusEndSet b) :
    connectedComponentIn (torusEndSet false ∪ torusEndSet true) x = torusEndSet b := by
  have hx2 : x.2 = iccEnd b := mem_torusEndSet.mp hx
  have hxeq : x = (x.1, iccEnd b) := Prod.ext rfl hx2
  have hset : torusEndSet false ∪ torusEndSet true =
      (Set.univ : Set Torus) ×ˢ ({iccEnd false, iccEnd true} : Set (Icc (0 : ℝ) 1)) := by
    ext p
    constructor
    · rintro (hp | hp)
      · rcases hp with ⟨z, rfl⟩
        exact Set.mk_mem_prod (mem_univ z) (by simp)
      · rcases hp with ⟨z, rfl⟩
        exact Set.mk_mem_prod (mem_univ z) (by simp)
    · rintro ⟨-, hp⟩
      rcases hp with hp | hp
      · left
        exact ⟨p.1, Prod.ext rfl hp.symm⟩
      · right
        exact ⟨p.1, Prod.ext rfl hp.symm⟩
  rw [hxeq, hset]
  rw [DifferentialGeometry.Topology.connectedComponentIn_prod_of_preconnected
    (A := Torus) (B := Icc (0 : ℝ) 1)
    (s := ({iccEnd false, iccEnd true} : Set (Icc (0 : ℝ) 1)))
    (a := x.1) (b := iccEnd b) isPreconnected_univ (by cases b <;> simp)]
  ext p
  constructor
  · rintro ⟨-, hp⟩
    rw [Set.mem_singleton_iff] at hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact Set.mk_mem_prod (mem_univ z) (by simp)

theorem torusEnd_mem_boundary74 (b : Bool) :
    ((1 : Torus), iccEnd b) ∈ (𝓡∂ 3).boundary (torusIntervalPiece F hF hFb hFi).Piece := by
  rw [torusInterval_boundary_eq]
  cases b
  exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]

def torusIntervalFace (b : Bool) : ModelBoundaryFace (torusIntervalPiece F hF hFb hFi) :=
  ⟨torusEndSet b, ((1 : Torus), iccEnd b), torusEnd_mem_boundary74 F hF hFb hFi b, by
    rw [torusInterval_boundary_eq]
    exact (connectedComponentIn_torusEnd b ⟨_, rfl⟩).symm⟩

theorem torusIntervalFace_val (b : Bool) :
    (torusIntervalFace F hF hFb hFi b).1 =
      slimModelEnd (SlimModel.torusInterval (torusIntervalPieceDiffeo F hF hFb hFi)) b :=
  rfl

theorem torusIntervalFace_exhausted (Fc : ModelBoundaryFace (torusIntervalPiece F hF hFb hFi)) :
    ∃ b, torusIntervalFace F hF hFb hFi b = Fc := by
  obtain ⟨C, x, hx, rfl⟩ := Fc
  have hx' : x ∈ torusEndSet false ∪ torusEndSet true := by
    rw [← torusInterval_boundary_eq F hF hFb hFi]
    exact hx
  have key : ∀ b, x ∈ torusEndSet b → ∃ b', torusIntervalFace F hF hFb hFi b' =
      ⟨connectedComponentIn ((𝓡∂ 3).boundary (torusIntervalPiece F hF hFb hFi).Piece) x, x, hx,
        rfl⟩ := by
    intro b hb
    refine ⟨b, Subtype.ext ?_⟩
    change torusEndSet b = connectedComponentIn
      ((𝓡∂ 3).boundary (torusIntervalPiece F hF hFb hFi).Piece) x
    rw [torusInterval_boundary_eq]
    exact (connectedComponentIn_torusEnd b hb).symm
  rcases hx' with h | h
  exacts [key false h, key true h]

theorem image_torusInterval_end (b : Bool) :
    (torusIntervalPiece F hF hFb hFi).map ''
        slimModelEnd (SlimModel.torusInterval (torusIntervalPieceDiffeo F hF hFb hFi)) b =
      range fun z => F (z, iccEnd b) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

end Torus

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

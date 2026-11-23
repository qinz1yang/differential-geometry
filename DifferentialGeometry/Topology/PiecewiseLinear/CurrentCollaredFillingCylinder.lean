module

public import DifferentialGeometry.Topology.PiecewiseLinear.CollaredFillingCylinderSquare
public import DifferentialGeometry.Topology.PiecewiseLinear.FillingFaceIsolation
public import DifferentialGeometry.Topology.Compactness.Tube
public import DifferentialGeometry.Topology.PiecewiseLinear.InteriorFillingQuadrantRegions
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCellSides
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnClosure
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLModelCharts
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSchoenflies
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import DifferentialGeometry.Topology.BicollaredComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.MetricSpace.BoundedFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSolidTorusTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.FillingBoundaryCollarExterior
public import DifferentialGeometry.Topology.PiecewiseLinear.FillingCollarRibbonTraces

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem exists_collar_sheet_localization_of_annular_contacts
    {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {X Y As Bs D F J₀ J₁ : Set M}
    (hcellA : IsPLCellOn 3 X As) (hcellB : IsPLCellOn 3 Y Bs)
    (hF : IsAnnulusOn F J₀ J₁) (hD : IsAnnulusOn D J₀ J₁)
    (hDF : D ∩ F = J₀ ∪ J₁)
    {P R L : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hR : IsCompact R) (hRP : R ⊆ P)
    (hfront : u '' frontier R = D ∪ F)
    (hfirst : As ∩ u '' R = F) (hsecond : Bs ∩ u '' R = D)
    (hL : L ∈ 𝓝ˢ[frontier R] (frontier R ∩ u ⁻¹' (J₀ ∪ J₁)))
    {c : ℝ} (hc : 0 < c)
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : ContinuousOn ρ (frontier R ×ˢ Icc (0 : ℝ) c))
    (hρP : MapsTo ρ (frontier R ×ˢ Icc (0 : ℝ) c) P)
    (hbottom : ∀ x ∈ frontier R, ρ (x, 0) = x)
    (hpositive : MapsTo ρ (frontier R ×ˢ Ioc (0 : ℝ) c) Rᶜ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ ∀ x ∈ frontier R, ∀ t ∈ Ioc (0 : ℝ) d,
      u (ρ (x, t)) ∈ As ∪ Bs → x ∈ L := by
  obtain ⟨V, hV, hJV, hVL⟩ := mem_nhdsSetWithin.mp hL
  let K := frontier R \ V
  have hfrontP : frontier R ⊆ P := hR.isClosed.frontier_subset.trans hRP
  have hK : IsCompact K :=
    (hR.of_isClosed_subset isClosed_frontier hR.isClosed.frontier_subset).diff hV
  have hKP : K ⊆ P := sdiff_subset.trans hfrontP
  have huK : IsCompact (u '' K) := hK.image_of_continuousOn (hu.continuousOn.mono hKP)
  have hnoJ : Disjoint (u '' K) (J₀ ∪ J₁) := by
    refine disjoint_left.mpr ?_
    rintro y ⟨x, hx, rfl⟩ hy
    exact hx.2 (hJV ⟨hx.1, hy⟩)
  have hFA : F ⊆ As := fun x hx => (hfirst.symm.subset hx).1
  have hDB : D ⊆ Bs := fun x hx => (hsecond.symm.subset hx).1
  have hdisF : Disjoint (F \ (J₀ ∪ J₁)) Bs := by
    refine disjoint_left.mpr fun x hx hxB => ?_
    exact hx.2 (hDF.subset ⟨hsecond.subset ⟨hxB, (hfirst.symm.subset hx.1).2⟩, hx.1⟩)
  have hdisD : Disjoint (D \ (J₀ ∪ J₁)) As := by
    refine disjoint_left.mpr fun x hx hxA => ?_
    exact hx.2 (hDF.subset ⟨hx.1, hfirst.subset ⟨hxA, (hsecond.symm.subset hx.1).2⟩⟩)
  have hAs : IsClosed As := hcellA.boundary_eq_frontier ▸ isClosed_frontier
  have hBs : IsClosed Bs := hcellB.boundary_eq_frontier ▸ isClosed_frontier
  obtain ⟨hchartA⟩ := hcellA.nonempty_chartedSpace_boundary
  obtain ⟨hchartB⟩ := hcellB.nonempty_chartedSpace_boundary
  let _ := hchartA
  let _ := hchartB
  obtain ⟨O₀, hO₀, hK₀, -, hO₀A, hO₀B⟩ :=
    hF.exists_open_isolation_of_isClosed hFA hBs hdisF
      (huK.inter_right hF.isCompact.isClosed).isClosed
      (fun x hx => ⟨hx.2, fun hj => disjoint_left.mp hnoJ hx.1 hj⟩)
      isOpen_univ (subset_univ _)
  obtain ⟨O₁, hO₁, hK₁, -, hO₁B, hO₁A⟩ :=
    hD.exists_open_isolation_of_isClosed hDB hAs hdisD
      (huK.inter_right hD.isCompact.isClosed).isClosed
      (fun x hx => ⟨hx.2, fun hj => disjoint_left.mp hnoJ hx.1 hj⟩)
      isOpen_univ (subset_univ _)
  have hKO : u '' K ⊆ O₀ ∪ O₁ := by
    rintro y hy
    have hyfront := hfront.subset ((image_mono sdiff_subset) hy)
    rcases hyfront with hyD | hyF
    · exact Or.inr (hK₁ ⟨hy, hyD⟩)
    · exact Or.inl (hK₀ ⟨hy, hyF⟩)
  have hOtrace : (O₀ ∪ O₁) ∩ (As ∪
      Bs) ⊆ D ∪ F := by
    rintro y ⟨hyO | hyO, hyA | hyB⟩
    · exact Or.inr (hO₀A ⟨subset_closure hyO, hyA⟩).1
    · exact (disjoint_left.mp hO₀B (subset_closure hyO) hyB).elim
    · exact (disjoint_left.mp hO₁A (subset_closure hyO) hyA).elim
    · exact Or.inl (hO₁B ⟨subset_closure hyO, hyB⟩).1
  have hprod : K ×ˢ Icc (0 : ℝ) c ⊆ frontier R ×ˢ Icc (0 : ℝ) c :=
    prod_mono_left sdiff_subset
  have hcomp : ContinuousOn (fun z => u (ρ z)) (K ×ˢ Icc (0 : ℝ) c) :=
    hu.continuousOn.comp (hρ.mono hprod) (hρP.mono_left hprod)
  obtain ⟨d, hd, hdc, hshort⟩ := IsCompact.exists_image_prod_Icc_subset hK hc hcomp
    (mapsTo_univ _ _) (fun x hx => by rw [hbottom x hx.1]; exact mem_image_of_mem u hx)
    (mem_nhdsSetWithin.mpr ⟨O₀ ∪ O₁, hO₀.union hO₁, hKO, inter_subset_left⟩)
  refine ⟨d, hd, hdc, ?_⟩
  intro x hx t ht hsheet
  by_contra hxL
  have hxK : x ∈ K := ⟨hx, fun hxV => hxL (hVL ⟨hxV, hx⟩)⟩
  have hyO := hshort (mem_image_of_mem (fun z => u (ρ z))
    (show (x, t) ∈ K ×ˢ Icc (0 : ℝ) d from ⟨hxK, ht.1.le, ht.2⟩))
  obtain ⟨z, hz, hzu⟩ := hfront.symm.subset (hOtrace ⟨hyO, hsheet⟩)
  have hzt : z = ρ (x, t) :=
    hu.injOn (hfrontP hz) (hρP ⟨hx, ht.1.le, ht.2.trans hdc⟩) hzu
  exact hpositive ⟨hx, ht.1, ht.2.trans hdc⟩ (hzt ▸ hR.isClosed.frontier_subset hz)

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem paired_filling_model_regions_of_cell_contacts
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A As B Bs D F J₀ J₁ : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRint : R.space ⊆ interior P)
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : As ∩ u '' R.space = F)
    (hcontactB : Bs ∩ u '' R.space = D)
    (hJDF : J₀ ∪ J₁ ⊆ D ∩ F)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' markedAxis) = ![J₀, J₁] k)
    (hfirst : ∀ k, u '' (f k '' (markedRibbon 0 ∪ markedRibbon 2)) =
      u '' C k ∩ As)
    (hsecond : ∀ k, u '' (f k '' (markedRibbon 1 ∪ markedRibbon 3)) =
      u '' C k ∩ Bs)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' markedRibbon l) = u '' C k ∩
      ![As ∩ B,
        Bs ∩ A,
        As \ interior (B),
        Bs \ interior (A)] l)
    (hJC : ∀ k, ![J₀, J₁] k ⊆ interior (u '' C k)) :
    let X := closure (interior (P ∩ u ⁻¹' (A)))
    let Y := closure (interior (P ∩ u ⁻¹' (B)))
    let Z := (f 0 '' markedAxis) ∪ (f 1 '' markedAxis)
    R.space ⊆ interior P ∧ IsClosed X ∧ IsClosed Y ∧
      closure (interior X) = X ∧ closure (interior Y) = Y ∧
      IsClosed R.space ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧
      R.space ∩ frontier X ⊆ frontier R.space ∧
      R.space ∩ frontier Y ⊆ frontier R.space ∧
      frontier R.space ⊆ frontier X ∪ frontier Y ∧
      (∀ k, f k '' (markedRibbon 0 ∪ markedRibbon 2) = C k ∩ frontier X ∧
        f k '' (markedRibbon 1 ∪ markedRibbon 3) = C k ∩ frontier Y ∧
        (∀ l : Fin 4, f k '' markedRibbon l = C k ∩
          ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y,
            frontier Y \ interior X] l) ∧ f k '' markedAxis ⊆ interior (C k)) ∧
      IsPolyhedron Z ∧ Z ⊆ frontier R.space ∧
      Z = Function.invFunOn u P '' (J₀ ∪ J₁) := by
  let X := closure (interior (P ∩ u ⁻¹' (A)))
  let Y := closure (interior (P ∩ u ⁻¹' (B)))
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hRP : R.space ⊆ P := hRint.trans interior_subset
  have hclosed : IsClosed R.space := (isPolyhedron_space R).isClosed
  have hreg : closure (interior R.space) = R.space :=
    (closure_minimal interior_subset hclosed).antisymm
      (hR.subset_closure_interior_space (by simp))
  have hconn : IsConnected (interior R.space) :=
    (isConnected_interior_space_and_compl (Set.toFinite R.faces) hR
      (hsolid.isConnected_frontier hclosed) hsolid.interior_nonempty).1
  obtain ⟨-, hX, hY, hregX, hregY, -, hclosedR, hregR, hconnR, -, -, hRX, hRY, hFR, -⟩ :=
    hu.filling_regions_of_cell_contacts hcellA hcellB hRint hclosed hreg hconn
      hfront hcontactA hcontactB hJDF
  have hregA : closure (interior (A)) =
      A := by
    rw [← hcellA.sdiff_boundary_eq_interior]
    exact hcellA.closure_sdiff_boundary
  have hregB : closure (interior (B)) =
      B := by
    rw [← hcellB.sdiff_boundary_eq_interior]
    exact hcellB.closure_sdiff_boundary
  have hcanonical (k : Fin 2) :
      f k '' (markedRibbon 0 ∪ markedRibbon 2) = C k ∩ frontier X ∧
      f k '' (markedRibbon 1 ∪ markedRibbon 3) = C k ∩ frontier Y ∧
      ∀ l : Fin 4, f k '' markedRibbon l = C k ∩
        ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] l := by
    have hA := hfirst k
    have hB := hsecond k
    have hpg := hpages k
    rw [hcellA.boundary_eq_frontier] at hA hpg
    rw [hcellB.boundary_eq_frontier] at hB hpg
    exact hu.crossing_traces_of_image hP.isPolyhedron.isClosed (hCP k) (hf k)
      hcellA.isCompact.isClosed hcellB.isCompact.isClosed hregA hregB hA hB hpg
  have haxisSub : markedAxis ⊆ spliceCylinder :=
    (marked_axis_subset_ribbon 0).trans (marked_ribbon_subset_cylinder 0)
  have haxisIn (k : Fin 2) : f k '' markedAxis ⊆ C k :=
    (image_mono haxisSub).trans (hf k).image_eq.subset
  have haxisInt (k : Fin 2) : f k '' markedAxis ⊆ interior (C k) := by
    intro x hx
    have hux := hJC k ((haxis k).subset (mem_image_of_mem u hx))
    rw [← hu.image_interior_of_isCompact_subset_interior (hC k).isCompact (hCP k)] at hux
    obtain ⟨y, hy, heq⟩ := hux
    exact hu.injOn (interior_subset (hCP k (interior_subset hy)))
      (interior_subset (hCP k (haxisIn k hx))) heq ▸ hy
  have haxisBack (k : Fin 2) : f k '' markedAxis = τ '' (![J₀, J₁] k) := by
    rw [← haxis k, image_image]
    symm
    exact (image_congr fun x hx => hleft (interior_subset (hCP k (haxisIn k hx)))).trans
      (image_id' _)
  have haxisFront (k : Fin 2) : f k '' markedAxis ⊆ frontier R.space := by
    intro x hx
    have hux := (haxis k).subset (mem_image_of_mem u hx)
    have hJ : ![J₀, J₁] k ⊆ D ∩ F := by
      fin_cases k
      · exact subset_union_left.trans hJDF
      · exact subset_union_right.trans hJDF
    obtain ⟨y, hy, hyx⟩ := (hcontactB.symm.subset (hJ hux).1).2
    have hyx' : y = x := hu.injOn (hRP hy) (interior_subset (hCP k (haxisIn k hx))) hyx
    have hxR : x ∈ R.space := hyx' ▸ hy
    have hxX : x ∈ frontier X := ((hcanonical k).1.subset
      (image_mono ((marked_axis_subset_ribbon 0).trans subset_union_left) hx)).2
    exact hRX ⟨hxR, hxX⟩
  have haxisPoly (k : Fin 2) : IsPolyhedron (f k '' markedAxis) := by
    have hp : IsPolyhedron markedAxis :=
      (isHPolytope_singleton (0 : ℝ × ℝ)).isPolyhedron.prod isHPolytope_Icc.isPolyhedron
    exact ((hf k).isPiecewiseAffineOn.mono_of_isPolyhedron hp haxisSub).isPolyhedron_image hp
  refine ⟨hRint, hX, hY, hregX, hregY, hclosedR, hregR, hconnR, hRX, hRY, hFR,
    fun k => ⟨(hcanonical k).1, (hcanonical k).2.1, (hcanonical k).2.2, haxisInt k⟩,
    (haxisPoly 0).union (haxisPoly 1), union_subset (haxisFront 0) (haxisFront 1), ?_⟩
  rw [haxisBack 0, haxisBack 1, image_union]
  rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_filling_boundary_exterior_collar_of_cell_contacts
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A As B Bs D F J₀ J₁ S : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRint : R.space ⊆ interior P)
    (hRS : u '' R.space ⊆ interior S)
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : As ∩ u '' R.space = F)
    (hcontactB : Bs ∩ u '' R.space = D)
    (hJDF : J₀ ∪ J₁ ⊆ D ∩ F)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' markedAxis) = ![J₀, J₁] k)
    (hfirst : ∀ k, u '' (f k '' (markedRibbon 0 ∪ markedRibbon 2)) =
      u '' C k ∩ As)
    (hsecond : ∀ k, u '' (f k '' (markedRibbon 1 ∪ markedRibbon 3)) =
      u '' C k ∩ Bs)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' markedRibbon l) = u '' C k ∩
      ![As ∩ B,
        Bs ∩ A,
        As \ interior (B),
        Bs \ interior (A)] l)
    (hJC : ∀ k, ![J₀, J₁] k ⊆ interior (u '' C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (crossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) (hdis : Disjoint (C 0) (C 1)) :
    let J := (f 0 '' markedAxis) ∪ (f 1 '' markedAxis)
    let B := fun k => f k '' (cornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      J = Function.invFunOn u P '' (J₀ ∪ J₁) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior S ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      ∀ k, ∀ p ∈ cornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (cornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ As ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ Bs ↔
            p.1 = (if a k then t / 2 else -t / 2)) := by
  obtain ⟨hRint, hX, hY, -, -, hclosedR, hregR, hconnR, hRX, hRY, hfrontR,
      hmodelData, -, -, haxisModel⟩ :=
    paired_filling_model_regions_of_cell_contacts hcellA hcellB hP hu R hR hsolid hRint
      hfront hcontactA hcontactB hJDF hC hCP hf haxis hfirst hsecond hpages hJC
  let O := interior P ∩ u ⁻¹' interior S
  have hO : IsOpen O :=
    (hu.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_interior
  have hRO : frontier R.space ⊆ O := by
    intro x hx
    exact ⟨hRint (hclosedR.frontier_subset hx),
      hRS ⟨x, hclosedR.frontier_subset hx, rfl⟩⟩
  have hOnhds : O ∈ 𝓝ˢ[P] (frontier R.space) :=
    mem_nhdsSetWithin.mpr ⟨O, hO, hRO, inter_subset_left⟩
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, hW, hWO,
      hρ, hzero, htrace, hpositive, hread⟩ :=
    exists_filling_boundary_exterior_collar_preserving_corners hP R hR hRint hf hends a b
      (fun k => (hmodelData k).1) (fun k => (hmodelData k).2.1)
      (fun k => (hmodelData k).2.2.1) hX hY hquad hRX hRY hfrontR
      (fun k => (hmodelData k).2.2.2) hdis hCP hOnhds
  obtain ⟨-, -, -, -, -, hboundary, -⟩ :=
    hu.filling_regions_of_cell_contacts hcellA hcellB hRint hclosedR hregR hconnR
      hfront hcontactA hcontactB hJDF
  refine ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, haxisModel,
    hW, hWO.trans inter_subset_left, ?_, hρ, hzero, htrace, hpositive, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hWO hx).2.2
  · intro k p hp s hs hpoint t ht
    have hm := hρ.bijOn.mapsTo
      (show (f k (p, s), t) ∈ frontier R.space ×ˢ Icc (0 : ℝ) c from ⟨(hLB hpoint).1, ht⟩)
    have hlocal := hboundary _ (hWO hm).1
    have hr := hread k p hp s hs hpoint t ht
    exact ⟨hr.1, hlocal.1.symm.trans hr.2.1, hlocal.2.symm.trans hr.2.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_filling_collar_traces_of_cell_contacts
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A As B Bs D F J₀ J₁ S : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRint : R.space ⊆ interior P)
    (hRS : u '' R.space ⊆ interior S)
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : As ∩ u '' R.space = F)
    (hcontactB : Bs ∩ u '' R.space = D)
    (hJDF : J₀ ∪ J₁ ⊆ D ∩ F)
    (hF : IsAnnulusOn F J₀ J₁) (hD : IsAnnulusOn D J₀ J₁)
    (hDF : D ∩ F = J₀ ∪ J₁)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' markedAxis) = ![J₀, J₁] k)
    (hfirst : ∀ k, u '' (f k '' (markedRibbon 0 ∪ markedRibbon 2)) =
      u '' C k ∩ As)
    (hsecond : ∀ k, u '' (f k '' (markedRibbon 1 ∪ markedRibbon 3)) =
      u '' C k ∩ Bs)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' markedRibbon l) = u '' C k ∩
      ![As ∩ B,
        Bs ∩ A,
        As \ interior (B),
        Bs \ interior (A)] l)
    (hJC : ∀ k, ![J₀, J₁] k ⊆ interior (u '' C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (crossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) (hdis : Disjoint (C 0) (C 1)) :
    let J := (f 0 '' markedAxis) ∪ (f 1 '' markedAxis)
    let B := fun k => f k '' (cornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      J = Function.invFunOn u P '' (J₀ ∪ J₁) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior S ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      (∀ k, ∀ p ∈ cornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (cornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ As ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ Bs ↔
            p.1 = (if a k then t / 2 else -t / 2))) ∧
      ∀ x ∈ frontier R.space, ∀ t ∈ Ioc (0 : ℝ) c,
        (u (ρ (x, t)) ∈ As ↔
          ∃ k p s, p ∈ cornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.2 = (if b k then t / 2 else -t / 2)) ∧
        (u (ρ (x, t)) ∈ Bs ↔
          ∃ k p s, p ∈ cornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.1 = (if a k then t / 2 else -t / 2)) := by
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, hJid, hW, hWP, huW,
      hρ, hzero, htrace, hpositive, hread⟩ :=
    exists_filling_boundary_exterior_collar_of_cell_contacts hcellA hcellB hP hu R
      hR hsolid hRint hRS hfront hcontactA hcontactB hJDF hC hCP hf haxis hfirst hsecond
      hpages hJC hends a b hquad hdis
  have hRP : R.space ⊆ P := hRint.trans interior_subset
  have hRc := (isPolyhedron_space R).isCompact
  have hfrontP : frontier R.space ⊆ P := hRc.isClosed.frontier_subset.trans hRP
  have hJpre : frontier R.space ∩ u ⁻¹' (J₀ ∪ J₁) ⊆
      (f 0 '' markedAxis) ∪ (f 1 '' markedAxis) := by
    rw [hJid]
    intro x hx
    exact ⟨u x, hx.2, hu.injOn.leftInvOn_invFunOn (hfrontP hx.1)⟩
  have hLn : L.space ∈ 𝓝ˢ[frontier R.space]
      (frontier R.space ∩ u ⁻¹' (J₀ ∪ J₁)) := by
    rw [nhdsSetWithin, Filter.mem_inf_principal, mem_nhdsSet_iff_forall]
    intro x hx
    exact Filter.mem_inf_principal.mp (hLnhds x (hJpre hx))
  obtain ⟨d, hd, hdc, hlocal⟩ :=
    exists_collar_sheet_localization_of_annular_contacts hcellA hcellB hF hD hDF hu hRc hRP
      hfront hcontactA hcontactB hLn hc
      hρ.isPiecewiseAffineOn.continuousOn
      (hρ.bijOn.mapsTo.mono_right (hWP.trans interior_subset)) hzero
      (fun z hz => (hpositive hz).2)
  let W' := ρ '' (frontier R.space ×ˢ Icc (0 : ℝ) d)
  have hsmall : frontier R.space ×ˢ Icc (0 : ℝ) d ⊆
      frontier R.space ×ˢ Icc (0 : ℝ) c :=
    prod_mono_right (Icc_subset_Icc le_rfl hdc)
  have hpoly : IsPolyhedron (frontier R.space ×ˢ Icc (0 : ℝ) d) :=
    (isPolyhedron_space R).frontier.prod isHPolytope_Icc.isPolyhedron
  have hρ' : IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) d) W' :=
    hρ.restrict hpoly hsmall
  have hWW : W' ⊆ W := (image_mono hsmall).trans hρ.image_eq.subset
  have htrace' : W' ∩ R.space = frontier R.space := by
    refine Subset.antisymm ((inter_subset_inter_left _ hWW).trans htrace.subset) ?_
    intro x hx
    exact ⟨⟨(x, 0), ⟨hx, le_rfl, hd.le⟩, hzero x hx⟩, hRc.isClosed.frontier_subset hx⟩
  have hrepr : ∀ x ∈ L.space, ∃ k p s,
      p ∈ cornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧ x = f k (p, s) := by
    intro x hx
    rcases (hLB hx).2 with hx | hx
    · obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, hps⟩ := hx
      exact ⟨0, p, s, hp, hs, hps.symm⟩
    · obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, hps⟩ := hx
      exact ⟨1, p, s, hp, hs, hps.symm⟩
  refine ⟨d, L, W', ρ, hd, hdc.trans hc1, hLfin, hL, hLB, hJL, hLnhds, hJid,
    hρ'.isPiecewiseAffineOn.isPolyhedron_image hpoly, hWW.trans hWP,
    (image_mono hWW).trans huW, hρ', hzero, htrace', ?_, ?_, ?_⟩
  · intro z hz
    exact hpositive ⟨hz.1, hz.2.1, hz.2.2.trans hdc⟩
  · intro k p hp s hs hx t ht
    exact hread k p hp s hs hx t ⟨ht.1, ht.2.trans hdc⟩
  · intro x hx t ht
    have ht' : t ∈ Icc (0 : ℝ) c := ⟨ht.1.le, ht.2.trans hdc⟩
    constructor
    · constructor
      · intro hy
        have hxL := hlocal x hx t ht (Or.inl hy)
        obtain ⟨k, p, s, hp, hs, hps⟩ := hrepr x hxL
        refine ⟨k, p, s, hp, hs, hps, hxL, ?_⟩
        rw [hps] at hy hxL
        exact (hread k p hp s hs hxL t ht').2.1.mp hy
      · rintro ⟨k, p, s, hp, hs, hps, hxL, hp₂⟩
        rw [hps] at hxL ⊢
        exact (hread k p hp s hs hxL t ht').2.1.mpr hp₂
    · constructor
      · intro hy
        have hxL := hlocal x hx t ht (Or.inr hy)
        obtain ⟨k, p, s, hp, hs, hps⟩ := hrepr x hxL
        refine ⟨k, p, s, hp, hs, hps, hxL, ?_⟩
        rw [hps] at hy hxL
        exact (hread k p hp s hs hxL t ht').2.2.mp hy
      · rintro ⟨k, p, s, hp, hs, hps, hxL, hp₁⟩
        rw [hps] at hxL ⊢
        exact (hread k p hp s hs hxL t ht').2.2.mpr hp₁

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_filling_ribbon_traces_of_cell_contacts
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A As B Bs D F J₀ J₁ S : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRint : R.space ⊆ interior P)
    (hRS : u '' R.space ⊆ interior S)
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : As ∩ u '' R.space = F)
    (hcontactB : Bs ∩ u '' R.space = D)
    (hJDF : J₀ ∪ J₁ ⊆ D ∩ F)
    (hF : IsAnnulusOn F J₀ J₁) (hD : IsAnnulusOn D J₀ J₁)
    (hDF : D ∩ F = J₀ ∪ J₁)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' markedAxis) = ![J₀, J₁] k)
    (hfirst : ∀ k, u '' (f k '' (markedRibbon 0 ∪ markedRibbon 2)) =
      u '' C k ∩ As)
    (hsecond : ∀ k, u '' (f k '' (markedRibbon 1 ∪ markedRibbon 3)) =
      u '' C k ∩ Bs)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' markedRibbon l) = u '' C k ∩
      ![As ∩ B,
        Bs ∩ A,
        As \ interior (B),
        Bs \ interior (A)] l)
    (hJC : ∀ k, ![J₀, J₁] k ⊆ interior (u '' C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (crossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) (hdis : Disjoint (C 0) (C 1)) :
    let J := (f 0 '' markedAxis) ∪ (f 1 '' markedAxis)
    let B := fun k => f k '' (cornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      J = Function.invFunOn u P '' (J₀ ∪ J₁) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior S ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      (∀ k, ∀ p ∈ cornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (cornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ As ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ Bs ↔
            p.1 = (if a k then t / 2 else -t / 2))) ∧
      (∀ x ∈ frontier R.space, ∀ t ∈ Ioc (0 : ℝ) c,
        (u (ρ (x, t)) ∈ As ↔
          ∃ k p s, p ∈ cornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.2 = (if b k then t / 2 else -t / 2)) ∧
        (u (ρ (x, t)) ∈ Bs ↔
          ∃ k p s, p ∈ cornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.1 = (if a k then t / 2 else -t / 2))) ∧
      ∀ t ∈ Ioc (0 : ℝ) c,
        (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ As =
          ⋃ k, (u ∘ f k) ''
            ({((if a k then -t / 2 else t / 2), 0)} ×ˢ Icc (0 : ℝ) 1) ∧
        (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ Bs =
          ⋃ k, (u ∘ f k) ''
            ({(0, if b k then -t / 2 else t / 2)} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, hJid, -, hWP, huW,
      hρ, hzero, htrace, hpositive, hread, hfull⟩ :=
    exists_filling_collar_traces_of_cell_contacts hcellA hcellB hP hu R hR hsolid
      hRint hRS hfront hcontactA hcontactB hJDF hF hD hDF hC hCP hf haxis hfirst hsecond hpages
      hJC hends a b hquad hdis
  obtain ⟨-, hX, hY, -, -, hclosedR, -, -, hRX, hRY, -, hcanonical, -⟩ :=
    paired_filling_model_regions_of_cell_contacts hcellA hcellB hP hu R hR hsolid hRint
      hfront hcontactA hcontactB hJDF hC hCP hf haxis hfirst hsecond hpages hJC
  have hbase (k : Fin 2) :
      f k '' (cornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1) ⊆ frontier R.space := by
    obtain ⟨_, -, -, -, -, -, hB, -⟩ :=
      (hf k).exists_crossing_corner_collar_outside_filling (hends k) (a k) (b k)
        (hcanonical k).1 (hcanonical k).2.1 (hcanonical k).2.2.1 hX hY hclosedR
        (hquad k) hRX hRY
    exact hB.symm.subset.trans inter_subset_right
  have hLn (k : Fin 2) :
      L.space ∈ 𝓝ˢ[frontier R.space] (f k '' markedAxis) := by
    rw [nhdsSetWithin, Filter.mem_inf_principal, mem_nhdsSet_iff_forall]
    intro x hx
    apply Filter.mem_inf_principal.mp
    apply hLnhds x
    fin_cases k
    · exact Or.inl hx
    · exact Or.inr hx
  choose δ hδ hδ1 hshort using fun k =>
    (hf k).exists_short_corner_strip_in_neighborhood (a k) (b k) (hbase k) (hLn k)
  let d := min c (min (δ 0) (δ 1))
  have hd : 0 < d := lt_min hc (lt_min (hδ 0) (hδ 1))
  have hdc : d ≤ c := min_le_left _ _
  have hdt (k : Fin 2) : d ≤ δ k := by
    fin_cases k
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hfeet (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) d) (k : Fin 2)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      f k ((0, if b k then t / 2 else -t / 2), s) ∈ L.space ∧
      f k ((if a k then t / 2 else -t / 2, 0), s) ∈ L.space := by
    have hp₀ : (0, if b k then (1 : ℝ) / 2 else -1 / 2) ∈
        cornerBase (a k) (b k) := by
      right
      cases b k <;> norm_num
    have hp₁ : (if a k then (1 : ℝ) / 2 else -1 / 2, 0) ∈
        cornerBase (a k) (b k) := by
      left
      cases a k <;> norm_num
    have hh₀ := hshort k _ hp₀ s hs t ⟨ht.1.le, ht.2.trans (hdt k)⟩
    have hh₁ := hshort k _ hp₁ s hs t ⟨ht.1.le, ht.2.trans (hdt k)⟩
    constructor
    · cases hb : b k <;>
        simpa [hb, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using hh₀
    · cases ha : a k <;>
        simpa [ha, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using hh₁
  let W' := ρ '' (frontier R.space ×ˢ Icc (0 : ℝ) d)
  have hsmall : frontier R.space ×ˢ Icc (0 : ℝ) d ⊆
      frontier R.space ×ˢ Icc (0 : ℝ) c :=
    prod_mono_right (Icc_subset_Icc le_rfl hdc)
  have hpoly : IsPolyhedron (frontier R.space ×ˢ Icc (0 : ℝ) d) :=
    (isPolyhedron_space R).frontier.prod isHPolytope_Icc.isPolyhedron
  have hρ' : IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) d) W' :=
    hρ.restrict hpoly hsmall
  have hWW : W' ⊆ W := (image_mono hsmall).trans hρ.image_eq.subset
  have htrace' : W' ∩ R.space = frontier R.space := by
    refine Subset.antisymm ((inter_subset_inter_left _ hWW).trans htrace.subset) ?_
    intro x hx
    exact ⟨⟨(x, 0), ⟨hx, le_rfl, hd.le⟩, hzero x hx⟩, hclosedR.frontier_subset hx⟩
  refine ⟨d, L, W', ρ, hd, hdc.trans hc1, hLfin, hL, hLB, hJL, hLnhds, hJid,
    hρ'.isPiecewiseAffineOn.isPolyhedron_image hpoly, hWW.trans hWP,
    (image_mono hWW).trans huW, hρ', hzero, htrace', ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hpositive ⟨hz.1, hz.2.1, hz.2.2.trans hdc⟩
  · intro k p hp s hs hx t ht
    exact hread k p hp s hs hx t ⟨ht.1, ht.2.trans hdc⟩
  · intro x hx t ht
    exact hfull x hx t ⟨ht.1, ht.2.trans hdc⟩
  · intro t ht
    exact whole_collar_level_ribbon_traces a b ht.1 (ht.2.trans (hdc.trans hc1))
      hbase (hfeet t ht)
      (fun k p hp s hs hx => (hread k p hp s hs hx t ⟨ht.1.le, ht.2.trans hdc⟩).1)
      (fun x hx => hfull x hx t ⟨ht.1, ht.2.trans hdc⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_collared_filling_cylinder_of_cell_contacts
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A As B Bs D F J₀ J₁ S : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRint : R.space ⊆ interior P)
    (hRS : u '' R.space ⊆ interior S)
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : As ∩ u '' R.space = F)
    (hcontactB : Bs ∩ u '' R.space = D)
    (hJDF : J₀ ∪ J₁ ⊆ D ∩ F)
    (hF : IsAnnulusOn F J₀ J₁) (hD : IsAnnulusOn D J₀ J₁)
    (hDF : D ∩ F = J₀ ∪ J₁)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' markedAxis) = ![J₀, J₁] k)
    (hfirst : ∀ k, u '' (f k '' (markedRibbon 0 ∪ markedRibbon 2)) =
      u '' C k ∩ As)
    (hsecond : ∀ k, u '' (f k '' (markedRibbon 1 ∪ markedRibbon 3)) =
      u '' C k ∩ Bs)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' markedRibbon l) = u '' C k ∩
      ![As ∩ B,
        Bs ∩ A,
        As \ interior (B),
        Bs \ interior (A)] l)
    (hJC : ∀ k, ![J₀, J₁] k ⊆ interior (u '' C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (crossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) (hdis : Disjoint (C 0) (C 1))
    {g : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsCylindricalDiagram g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space)
    (hgends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g (p, 0) = g (p, 1))
    (hgfront : frontier R.space =
      g '' (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)) :
    let J := (f 0 '' markedAxis) ∪ (f 1 '' markedAxis)
    let B := fun k => f k '' (cornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
      (H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      let V := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      let D := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
      IsPLBall 2 D ∧ IsCylindricalDiagram H D (R.space ∪ W) ∧
      (∀ z ∈ D, H (z, 0) = H (z, 1)) ∧
      EqOn H g (V ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ frontier V, ∀ t ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1,
        H (squareShellFlatten c (p, t), s) = ρ (g (p, s), t)) ∧
      u '' (R.space ∪ W) ⊆ interior S ∧
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      J = Function.invFunOn u P '' (J₀ ∪ J₁) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior S ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      (∀ k, ∀ p ∈ cornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (cornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ As ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ Bs ↔
            p.1 = (if a k then t / 2 else -t / 2))) ∧
      (∀ x ∈ frontier R.space, ∀ t ∈ Ioc (0 : ℝ) c,
        (u (ρ (x, t)) ∈ As ↔
          ∃ k p s, p ∈ cornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.2 = (if b k then t / 2 else -t / 2)) ∧
        (u (ρ (x, t)) ∈ Bs ↔
          ∃ k p s, p ∈ cornerBase (a k) (b k) ∧ s ∈ Icc (0 : ℝ) 1 ∧
            x = f k (p, s) ∧ x ∈ L.space ∧ p.1 = (if a k then t / 2 else -t / 2))) ∧
      ∀ t ∈ Ioc (0 : ℝ) c,
        (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ As =
          ⋃ k, (u ∘ f k) ''
            ({((if a k then -t / 2 else t / 2), 0)} ×ˢ Icc (0 : ℝ) 1) ∧
        (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ Bs =
          ⋃ k, (u ∘ f k) ''
            ({(0, if b k then -t / 2 else t / 2)} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, haxisModel,
      hW, hWP, hWSp, hρ, hzero, htrace, hpositive, hread, hfull, hlevels⟩ :=
    exists_filling_ribbon_traces_of_cell_contacts hcellA hcellB hP hu
      R hR hsolid hRint hRS hfront hcontactA hcontactB hJDF hF hD hDF hC hCP hf haxis
      hfirst hsecond hpages hJC hends a b hquad hdis
  obtain ⟨hD, H, hH, hHends, hHbottom, hHshell⟩ :=
    hg.exists_expanded_square_of_outward_collar hgends hgfront hc hρ hzero htrace
  refine ⟨c, L, W, ρ, H, hD, hH, hHends, hHbottom, hHshell, ?_,
    hc, hc1, hLfin, hL, hLB, hJL, hLnhds, haxisModel,
    hW, hWP, hWSp, hρ, hzero, htrace, hpositive, hread, hfull, hlevels⟩
  rw [image_union]
  exact union_subset hRS hWSp

end DifferentialGeometry.Topology.PiecewiseLinear

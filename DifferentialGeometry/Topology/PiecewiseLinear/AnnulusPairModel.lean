module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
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
public import DifferentialGeometry.Topology.Collar.Bicollar.BicollaredComplement
public import DifferentialGeometry.Topology.MetricSpace.BoundedFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSolidTorusTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.TwoSidedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSurfaceSeparationTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.MoiseChain
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusOfOrientableEulerCharZero

public section
section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLTorus.exists_manifold_filling_in_solid_torus
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsPLTorus T)
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hsolid : IsTopologicalSolidTorus K.space) (hTK : T ⊆ K.space) :
    ∃ R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      frontier R.space = T ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧ R.space ⊆ K.space := by
  obtain ⟨L, hLfin, hL, hLc, hLspace⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨R, hRfin, hR, -, hfront, hreg, hint, hext⟩ :=
    hL.exists_isCombinatorialManifoldWithBoundary_boundaryComplex L (by simp) hLc
  let _ : Finite R.faces := hRfin.to_subtype
  have hRT : frontier R.space = T := hfront.trans hLspace
  refine ⟨R, hRfin, hR, hRT, hreg, hint, hext, ?_⟩
  exact DifferentialGeometry.Topology.subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl
    (isPolyhedron_space R).isCompact (isPolyhedron_space K).isCompact
    (hsolid.isConnected_compl_of_combinatorial_manifold hK).isPreconnected (hRT ▸ hTK)

theorem IsPLTorus.exists_manifold_filling_in_solid_torus_interior
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsPLTorus T)
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hsolid : IsTopologicalSolidTorus K.space) (hTK : T ⊆ interior K.space) :
    ∃ R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      frontier R.space = T ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧
      R.space ⊆ interior K.space := by
  obtain ⟨R, hRfin, hR, hfront, hreg, hint, hext, hRK⟩ :=
    hT.exists_manifold_filling_in_solid_torus hK hsolid (hTK.trans interior_subset)
  refine ⟨R, hRfin, hR, hfront, hreg, hint, hext, ?_⟩
  intro x hx
  by_cases hxi : x ∈ interior R.space
  · exact interior_mono hRK hxi
  · exact hTK (hfront ▸ And.intro (subset_closure hx) hxi)

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem isPLTorus_union_of_isPLHomeomorphOn_annuli
    {J : Set E} {K : Set F} (hJ : IsPLSphere 1 J) (hK : IsPLSphere 1 K)
    {A B : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    {σ : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) A)
    (hσ : IsPLHomeomorphOn σ (K ×ˢ Icc (0 : ℝ) 1) B)
    (hleft : A ∩ B = ρ '' (J ×ˢ {(0 : ℝ), 1}))
    (hright : A ∩ B = σ '' (K ×ˢ {(0 : ℝ), 1})) : IsPLTorus (A ∪ B) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨L, hLfin, hL, hLc, hLspace, hLboundary⟩ :=
    hρ.exists_annulus_complex hJ zero_lt_one
  obtain ⟨M, hMfin, hM, hMc, hMspace, hMboundary⟩ :=
    hσ.exists_annulus_complex hK zero_lt_one
  let _ : Finite L.faces := hLfin.to_subtype
  let _ : Finite M.faces := hMfin.to_subtype
  have hboundaryL : L.space ∩ M.space = (boundaryComplex 2 L).space := by
    rw [hLspace, hMspace, hLboundary, hleft]
  have hboundaryM : L.space ∩ M.space = (boundaryComplex 2 M).space := by
    rw [hLspace, hMspace, hMboundary, hright]
  obtain ⟨N, hNfin, hN, hNspace⟩ :=
    exists_isCombinatorialManifold_space_union L M hL hM hboundaryL hboundaryM
  let _ : Finite N.faces := hNfin.to_subtype
  have hNc : IsConnected N.space := by
    rw [hNspace]
    apply IsConnected.union ?_ hLc hMc
    obtain ⟨x, hx⟩ := hJ.nonempty
    rw [hLspace, hMspace, hleft]
    exact ⟨ρ (x, 0), ⟨(x, 0), ⟨hx, Or.inl rfl⟩, rfl⟩⟩
  obtain ⟨P, hPfin, hPspace⟩ := hK.isPolyhedron.exists_simplicialComplex
  let _ : Finite P.faces := hPfin.to_subtype
  have hMχ : eulerChar M = 0 :=
    eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc P M (hPspace.symm ▸ hK)
      zero_le_one (by rw [hPspace, hMspace]; exact hσ)
  have hNχ : eulerChar N = 0 := by
    rw [← eulerChar_eq_of_annulus_complement N L M hJ zero_lt_one
      (by rw [hLspace]; exact hρ) hNspace.symm
      (by rw [hLspace, hMspace]; exact hleft)]
    exact hMχ
  have htorus : IsPLTorus N.space := ⟨isPolyhedron_space N,
    hN.nonempty_homeomorph_torus_of_isOrientable_of_eulerChar_eq_zero N hNc
      (hN.isOrientable_euclidean_three N hNc) hNχ⟩
  rwa [hNspace, hLspace, hMspace] at htorus

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem IsPLAnnulusWithEnds.isPLTorus_union
    {A B J₀ J₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsPLAnnulusWithEnds A J₀ J₁) (hB : IsPLAnnulusWithEnds B J₀ J₁)
    (hinter : A ∩ B = J₀ ∪ J₁) : IsPLTorus (A ∪ B) := by
  obtain ⟨J, ρ, hJ, hρ, hρ₀, hρ₁⟩ := hA
  obtain ⟨K, σ, hK, hσ, hσ₀, hσ₁⟩ := hB
  apply isPLTorus_union_of_isPLHomeomorphOn_annuli hJ hK hρ hσ
  · rw [hinter, hρ₀, hρ₁, ← image_union, ← prod_union, singleton_union]
  · rw [hinter, hσ₀, hσ₁, ← image_union, ← prod_union, singleton_union]

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsPLHomeomorphInto.isPLTorus_invFunOn_of_annulus_pair
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P D A : Set (EuclideanSpace ℝ (Fin 3))}
    {u v w : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hv : IsPLHomeomorphInto 3 v D) (hw : IsPLHomeomorphInto 3 w A)
    {J : Set E} {K : Set F} (hJ : IsPLSphere 1 J) (hK : IsPLSphere 1 K)
    {ρ : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    {σ : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) D)
    (hσ : IsPLHomeomorphOn σ (K ×ˢ Icc (0 : ℝ) 1) A)
    (hDP : v '' D ⊆ u '' P) (hAP : w '' A ⊆ u '' P)
    (hmeet : v '' D ∩ w '' A = (v ∘ ρ) '' (J ×ˢ {(0 : ℝ), 1}))
    (hends : (v ∘ ρ) '' (J ×ˢ {(0 : ℝ), 1}) =
      (w ∘ σ) '' (K ×ˢ {(0 : ℝ), 1})) :
    IsPLTorus (Function.invFunOn u P '' (v '' D ∪ w '' A)) := by
  let τ := Function.invFunOn u P
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτ : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hDpoly : IsPolyhedron D := hρ.image_eq ▸
    (hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  have hApoly : IsPolyhedron A := hσ.image_eq ▸
    (hK.isPolyhedron.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hσ.isPiecewiseAffineOn hσ.bijOn.injOn
  have hρ' : IsPLHomeomorphOn ((τ ∘ v) ∘ ρ) (J ×ˢ Icc (0 : ℝ) 1)
      (τ '' (v '' D)) := by
    rw [← image_comp]
    exact hρ.trans (hv.isPLHomeomorphOn_invFunOn_comp hDpoly hu hDP)
  have hσ' : IsPLHomeomorphOn ((τ ∘ w) ∘ σ) (K ×ˢ Icc (0 : ℝ) 1)
      (τ '' (w '' A)) := by
    rw [← image_comp]
    exact hσ.trans (hw.isPLHomeomorphOn_invFunOn_comp hApoly hu hAP)
  have hinter : τ '' (v '' D) ∩ τ '' (w '' A) =
      ((τ ∘ v) ∘ ρ) '' (J ×ˢ {(0 : ℝ), 1}) := by
    rw [← hτ.image_inter hDP hAP, hmeet]
    simp only [image_comp]
  have hrims : ((τ ∘ v) ∘ ρ) '' (J ×ˢ {(0 : ℝ), 1}) =
      ((τ ∘ w) ∘ σ) '' (K ×ˢ {(0 : ℝ), 1}) := by
    simpa only [image_comp] using congrArg (image τ) hends
  have htorus := isPLTorus_union_of_isPLHomeomorphOn_annuli hJ hK hρ' hσ'
    hinter (hinter.trans hrims)
  simpa only [image_union] using htorus

theorem IsPLHomeomorphInto.exists_manifold_filling_of_annulus_pair_in_torus
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P D A : Set (EuclideanSpace ℝ (Fin 3))}
    {u v w : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hv : IsPLHomeomorphInto 3 v D) (hw : IsPLHomeomorphInto 3 w A)
    (N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNP : N.space ⊆ P)
    (hsolid : IsTopologicalSolidTorus N.space)
    {J : Set E} {K : Set F} (hJ : IsPLSphere 1 J) (hK : IsPLSphere 1 K)
    {ρ : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    {σ : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) D)
    (hσ : IsPLHomeomorphOn σ (K ×ˢ Icc (0 : ℝ) 1) A)
    (hDN : v '' D ⊆ u '' N.space) (hAN : w '' A ⊆ u '' N.space)
    (hmeet : v '' D ∩ w '' A = (v ∘ ρ) '' (J ×ˢ {(0 : ℝ), 1}))
    (hends : (v ∘ ρ) '' (J ×ˢ {(0 : ℝ), 1}) =
      (w ∘ σ) '' (K ×ˢ {(0 : ℝ), 1})) :
    ∃ R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      u '' frontier R.space = v '' D ∪ w '' A ∧
      closure (interior R.space) = R.space ∧ IsConnected (interior R.space) ∧
      IsConnected R.spaceᶜ ∧ R.space ⊆ N.space := by
  have hDP := hDN.trans (image_mono hNP)
  have hAP := hAN.trans (image_mono hNP)
  have htorus := hu.isPLTorus_invFunOn_of_annulus_pair hv hw hJ hK hρ hσ hDP hAP
    hmeet hends
  have hsub : Function.invFunOn u P '' (v '' D ∪ w '' A) ⊆ N.space := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := union_subset hDN hAN hx
    rw [hu.injOn.leftInvOn_invFunOn (hNP hy)]
    exact hy
  obtain ⟨R, hRfin, hR, hfront, hreg, hint, hext, hRN⟩ :=
    htorus.exists_manifold_filling_in_solid_torus hN hsolid hsub
  refine ⟨R, hRfin, hR, ?_, hreg, hint, hext, hRN⟩
  rw [hfront, image_image]
  exact (image_congr fun x hx =>
    hu.injOn.bijOn_image.invOn_invFunOn.2 (union_subset hDP hAP hx)).trans (image_id' _)

end DifferentialGeometry.Topology.PiecewiseLinear

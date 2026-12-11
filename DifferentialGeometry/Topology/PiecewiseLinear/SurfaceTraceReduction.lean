module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLSchoenflies
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCoincidentPush
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceDiskSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.BallUnionFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSubcomplexComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.PiercingGenerators
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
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
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
public import DifferentialGeometry.Topology.MetricSpace.BoundedFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSolidTorusTopology

public section

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.exists_relative_surface_disk_surgery
    {C U : Set (EuclideanSpace ℝ (Fin 3))} (hball : IsPLBall 3 C)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hD : IsPLBall 2 (K.space ∩ C))
    (hDC : K.space ∩ C ⊆ frontier C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn φ univ univ ∧ EqOn φ id Uᶜ ∧
      EqOn φ id (closure (K.space \ C)) ∧
      φ '' K.space = closure (K.space \ C) ∪ closure (frontier C \ K.space) := by
  have hC := hasPushProperty_of_isSimplyEmbedded_frontier hball
    hball.isPLSphere_frontier.isSimplyEmbedded
  let D := K.space ∩ C
  let A := closure (K.space \ D)
  have hDS : D ⊆ K.space := inter_subset_left
  have hA : IsPolyhedron A := (isPolyhedron_space K).closure_sdiff hD.isPolyhedron
  obtain ⟨f, hf⟩ := hD
  have hJ : D ∩ A = f '' stdSimplexBoundary 2 :=
    hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hf hDS
  have hAS : A ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hCA : C ∩ A ⊆ f '' stdSimplexBoundary 2 := by
    rintro x ⟨hxC, hxA⟩
    rw [← hJ]
    exact ⟨⟨hAS hxA, hxC⟩, hxA⟩
  have hdense : A ⊆ closure (A \ C) := by
    apply closure_mono
    rintro x ⟨hxS, hxD⟩
    exact ⟨subset_closure ⟨hxS, hxD⟩, fun hxC => hxD ⟨hxS, hxC⟩⟩
  obtain ⟨h, hh, -, hfixA, hfixU, himage⟩ :=
    (hC.2 D ⟨f, hf⟩ hDC).exists_homeomorph_fixed_on_of_inter_subset hf hA hCA hdense hU hCU
  have hcover : D ∪ A = K.space := by
    apply Subset.antisymm (union_subset hDS hAS)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hx, hxD⟩)
  have hAeq : A = closure (K.space \ C) := by
    apply congrArg closure
    ext x
    simp only [D, mem_sdiff, mem_inter_iff]
    tauto
  have hside : closure (frontier C \ D) = closure (frontier C \ K.space) := by
    apply congrArg closure
    ext x
    constructor
    · rintro ⟨hxC, hxD⟩
      exact ⟨hxC, fun hxS => hxD ⟨hxS, hC.1.isPolyhedron.isClosed.frontier_subset hxC⟩⟩
    · rintro ⟨hxC, hxS⟩
      exact ⟨hxC, fun hxD => hxS hxD.1⟩
  rw [hAeq] at hfixA
  rw [hcover, hside, hAeq, union_comm] at himage
  exact ⟨h, hh, hfixU, hfixA, himage⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.exists_relative_surface_disk_cancellation
    {C Ω : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsPLBall 3 C)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (h₁ : IsCombinatorialManifold 2 K) (h₂ : IsCombinatorialManifold 2 L)
    (hD : IsPLBall 2 (K.space ∩ C)) (hDC : K.space ∩ C ⊆ frontier C)
    (hcap : closure (frontier C \ K.space) ⊆ L.space)
    (hrest : IsClosed ((K.space \ C) ∩ L.space)) (hΩ : IsOpen Ω) (hCΩ : C ⊆ Ω) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id Ωᶜ ∧
      EqOn Φ id ((K.space \ C) ∩ L.space) ∧ Φ '' K.space ∩ L.space = (K.space \ C) ∩ L.space := by
  let D := K.space ∩ C
  let A := closure (K.space \ C)
  let F := closure (frontier C \ K.space)
  have hclosedC := hC.isPolyhedron.isClosed
  have hAS : A ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hFC : F ⊆ C := closure_minimal
    (sdiff_subset.trans hclosedC.frontier_subset) hclosedC
  have hAde : A = closure (K.space \ D) := by
    dsimp only [A]
    apply congrArg closure
    ext x
    simp only [D, mem_sdiff, mem_inter_iff]
    tauto
  have hFde : F = closure (frontier C \ D) := by
    dsimp only [F]
    apply congrArg closure
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun hxD => hx.2 hxD.1⟩
    · exact fun hx => ⟨hx.1, fun hxS => hx.2 ⟨hxS, hclosedC.frontier_subset hx.1⟩⟩
  have hF : IsPLBall 2 F := hFde ▸ hC.isPLSphere_frontier.isPLBall_closure_sdiff hD hDC
  obtain ⟨r, hr⟩ := hD
  have hACF : A ∩ C ⊆ F := by
    intro x hx
    have hxJ : x ∈ r '' stdSimplexBoundary 2 :=
      (h₁.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr inter_subset_left).subset
        ⟨⟨hAS hx.1, hx.2⟩, hAde ▸ hx.1⟩
    have hxF := (hC.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary
      hr hDC).superset hxJ
    exact hFde.symm ▸ hxF.2
  have hFR : Disjoint F ((K.space \ C) ∩ L.space) :=
    disjoint_left.mpr fun _ hxF hxR => hxR.1.2 (hFC hxF)
  obtain ⟨φ, hφ, hfix, hfixA, himage⟩ :=
    hC.exists_relative_surface_disk_surgery K h₁ ⟨r, hr⟩ hDC hΩ hCΩ
  have hφK := hφ.restrict (isPolyhedron_space K) (subset_univ _)
  have hpoly := (isPolyhedron_space K).image_of_isPiecewiseAffineOn
    hφK.isPiecewiseAffineOn hφK.bijOn.injOn
  obtain ⟨N, hNfin, hNspace⟩ := hpoly.exists_simplicialComplex
  let _ : Finite N.faces := hNfin.to_subtype
  have hφKN : IsPLHomeomorphOn φ K.space N.space := hNspace.symm ▸ hφK
  have hnew := h₁.of_isPLHomeomorphOn hφKN
  have hFnew : F ⊆ φ '' K.space := himage.symm ▸ subset_union_right
  have htrace : (φ '' K.space) ∩ L.space ⊆ F ∪ ((K.space \ C) ∩ L.space) := by
    rw [himage]
    rintro x ⟨hxA | hxF, hx₂⟩
    · by_cases hxC : x ∈ C
      · exact Or.inl (hACF ⟨hxA, hxC⟩)
      · exact Or.inr ⟨⟨hAS hxA, hxC⟩, hx₂⟩
    · exact Or.inl hxF
  obtain ⟨ψ, hψ, hψfix, hψrest, -, hψtrace⟩ :=
    hnew.exists_relative_push_of_coincident_disk N L h₂ hF (hNspace.symm ▸ hFnew)
      hcap hrest hFR (by rwa [hNspace]) hΩ (hFC.trans hCΩ)
  rw [hNspace] at hψtrace
  refine ⟨ψ ∘ φ, hφ.trans hψ, ?_, ?_, ?_⟩
  · intro x hx
    change ψ (φ x) = x
    rw [hfix hx]
    exact hψfix hx
  · intro x hx
    change ψ (φ x) = x
    rw [hfixA (subset_closure hx.1)]
    exact hψrest hx
  · rw [image_comp, hψtrace, himage]
    ext x
    constructor
    · rintro ⟨⟨hxA | hxF, hxnotF⟩, hx₂⟩
      · exact ⟨⟨hAS hxA, fun hxC => hxnotF (hACF ⟨hxA, hxC⟩)⟩, hx₂⟩
      · exact (hxnotF hxF).elim
    · rintro ⟨⟨hxS, hxC⟩, hx₂⟩
      exact ⟨⟨Or.inl (subset_closure ⟨hxS, hxC⟩), fun hxF => hxC (hFC hxF)⟩, hx₂⟩

theorem IsPLBall.exists_relative_surface_disk_cancellation_fixed_near_trace
    {C Ω : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsPLBall 3 C)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (h₁ : IsCombinatorialManifold 2 K) (h₂ : IsCombinatorialManifold 2 L)
    (hD : IsPLBall 2 (K.space ∩ C)) (hDC : K.space ∩ C ⊆ frontier C)
    (hcap : closure (frontier C \ K.space) ⊆ L.space)
    (hrest : IsClosed ((K.space \ C) ∩ L.space)) (hΩ : IsOpen Ω) (hCΩ : C ⊆ Ω) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 3)))
      (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ C ⊆ O ∧ closure O ⊆ Ω ∧
      Disjoint (closure O) ((K.space \ C) ∩ L.space) ∧
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id Oᶜ ∧
      (∀ x ∈ (K.space \ C) ∩ L.space, Φ =ᶠ[𝓝 x] id) ∧
      Φ '' K.space ∩ L.space = (K.space \ C) ∩ L.space := by
  have hCV : C ⊆ Ω \ ((K.space \ C) ∩ L.space) :=
    fun _ hx => ⟨hCΩ hx, fun hxR => hxR.1.2 hx⟩
  obtain ⟨O, hO, hCO, hOV⟩ := hC.isPolyhedron.isCompact.exists_isOpen_closure_subset
    ((hΩ.sdiff hrest).mem_nhdsSet.mpr hCV)
  obtain ⟨Φ, hΦ, hfix, -, htrace⟩ := hC.exists_relative_surface_disk_cancellation
    K L h₁ h₂ hD hDC hcap hrest hO hCO
  have hdis : Disjoint (closure O) ((K.space \ C) ∩ L.space) :=
    disjoint_left.mpr fun _ hx hxR => (hOV hx).2 hxR
  refine ⟨O, Φ, hO, hCO, hOV.trans sdiff_subset, hdis, hΦ, hfix, ?_, htrace⟩
  intro x hx
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
    (disjoint_right.mp hdis hx)] with y hy
  exact hfix (fun hyO => hy (subset_closure hyO))

theorem IsPLBall.exists_relative_second_surface_disk_cancellation
    {C Ω : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsPLBall 3 C)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (h₁ : IsCombinatorialManifold 2 K) (h₂ : IsCombinatorialManifold 2 L)
    (hD : IsPLBall 2 (K.space ∩ C)) (hDC : K.space ∩ C ⊆ frontier C)
    (hcap : closure (frontier C \ K.space) ⊆ L.space)
    (hrest : IsClosed ((K.space \ C) ∩ L.space)) (hΩ : IsOpen Ω) (hCΩ : C ⊆ Ω) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 3)))
      (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ C ⊆ O ∧ closure O ⊆ Ω ∧
      Disjoint (closure O) ((K.space \ C) ∩ L.space) ∧
      IsPLHomeomorphOn ψ univ univ ∧ EqOn ψ id Oᶜ ∧
      (∀ x ∈ (K.space \ C) ∩ L.space, ψ =ᶠ[𝓝 x] id) ∧
      K.space ∩ ψ '' L.space = (K.space \ C) ∩ L.space := by
  obtain ⟨O, Φ, hO, hCO, hOΩ, hdis, hΦ, hfix, hgerm, htrace⟩ :=
    hC.exists_relative_surface_disk_cancellation_fixed_near_trace
      K L h₁ h₂ hD hDC hcap hrest hΩ hCΩ
  let ψ := Function.invFunOn Φ univ
  have hleft : Function.LeftInverse ψ Φ := fun x => hΦ.bijOn.invOn_invFunOn.1 (mem_univ x)
  have hright : Function.RightInverse ψ Φ := fun x => hΦ.bijOn.invOn_invFunOn.2 (mem_univ x)
  have hfix' {x : EuclideanSpace ℝ (Fin 3)} (hx : Φ x = x) : ψ x = x := by
    exact (congrArg ψ hx.symm).trans (hleft x)
  refine ⟨O, ψ, hO, hCO, hOΩ, hdis, hΦ.symm, fun _ hx => hfix' (hfix hx), ?_, ?_⟩
  · intro x hx
    exact (hgerm x hx).mono fun _ hy => hfix' hy
  · ext x
    constructor
    · rintro ⟨hx₁, y, hy₂, hyx⟩
      have hx₂ : Φ x ∈ L.space := by rw [← hyx, hright]; exact hy₂
      have hxR := htrace.subset ⟨⟨x, hx₁, rfl⟩, hx₂⟩
      have heq : Φ x = x := hΦ.bijOn.injOn (mem_univ (Φ x)) (mem_univ x)
        ((hgerm (Φ x) hxR).self_of_nhds)
      exact heq ▸ hxR
    · intro hx
      exact ⟨hx.1.1, x, hx.2, hfix' (hgerm x hx).self_of_nhds⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.exists_strict_trace_subfamily_after_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {ι : Type*} [Finite ι] {D : Set E} {J : ι → Set E}
    (i : ι) {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hbd : r '' stdSimplexBoundary 2 = J i) (hDK : D ⊆ K.space)
    (hJ : ∀ j, IsPLSphere 1 (J j)) (hJK : ∀ j, J j ⊆ K.space)
    (hdis : Pairwise fun j k => Disjoint (J j) (J k)) :
    ∃ I : Set ι, Nat.card I < Nat.card ι ∧
      ((⋃ j, J j) \ D) = ⋃ j : I, J j.1 ∧
      (∀ j : I, Disjoint D (J j.1)) ∧ IsClosed ((⋃ j, J j) \ D) := by
  have hiD : J i ⊆ D := by
    rw [← hbd, ← hr.image_eq]
    exact image_mono fun _ hx => hx.1
  let I : Set ι := {j | Disjoint D (J j)}
  have hi : i ∉ I := by
    intro hi
    obtain ⟨x, hx⟩ := (hJ i).nonempty
    exact disjoint_left.mp hi (hiD hx) hx
  have hcard : Nat.card I < Nat.card ι := Set.ncard_lt_card (fun h => hi (h ▸ mem_univ i))
  have htrace : ((⋃ j, J j) \ D) = ⋃ j : I, J j.1 := by
    ext x
    constructor
    · rintro ⟨hx, hxD⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      have hji : j ≠ i := fun hji => hxD (hiD (hji ▸ hxj))
      have hjbd : Disjoint (J j) (r '' stdSimplexBoundary 2) := hbd.symm ▸ hdis hji
      rcases hK.subset_or_disjoint_disk K hr hDK (hJ j).isConnected.isPreconnected
        (hJK j) hjbd with hsub | hsep
      · exact (hxD (hsub hxj)).elim
      · exact mem_iUnion.mpr ⟨⟨j, hsep⟩, hxj⟩
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨j.1, hxj⟩, fun hxD => disjoint_left.mp j.2 hxD hxj⟩
  refine ⟨I, hcard, htrace, fun j => j.2, ?_⟩
  rw [htrace]
  exact isClosed_iUnion_of_finite fun j => (hJ j.1).isPolyhedron.isClosed

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem preconnected_left_of_closed_union {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hunion : IsPreconnected (A ∪ B)) (hinter : IsConnected (A ∩ B)) : IsPreconnected A := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro P Q hP hQ hcover hdis
  have hcase {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q)
      (hcover : A ⊆ P ∪ Q) (hdis : A ∩ (P ∩ Q) = ∅) (hJP : A ∩ B ⊆ P) : A ⊆ P := by
    have hcover' : A ∪ B ⊆ (A ∩ P ∪ B) ∪ (A ∩ Q) := by
      rintro x (hxA | hxB)
      · rcases hcover hxA with hxP | hxQ
        · exact Or.inl (Or.inl ⟨hxA, hxP⟩)
        · exact Or.inr ⟨hxA, hxQ⟩
      · exact Or.inl (Or.inr hxB)
    have hdis' : (A ∪ B) ∩ ((A ∩ P ∪ B) ∩ (A ∩ Q)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨-, hxP | hxB, hxQ⟩
      · exact (hdis.subset ⟨hxP.1, hxP.2, hxQ.2⟩).elim
      · exact (hdis.subset ⟨hxQ.1, hJP ⟨hxQ.1, hxB⟩, hxQ.2⟩).elim
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hunion
        (A ∩ P ∪ B) (A ∩ Q) ((hA.inter hP).union hB) (hA.inter hQ) hcover' hdis' with h | h
    · intro x hx
      rcases h (Or.inl hx) with hxP | hxB
      · exact hxP.2
      · exact hJP ⟨hx, hxB⟩
    · obtain ⟨x, hxA, hxB⟩ := hinter.nonempty
      exact False.elim ((hdis.subset ⟨hxA, hJP ⟨hxA, hxB⟩, (h (Or.inl hxA)).2⟩).elim)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hinter.isPreconnected P Q hP hQ
      (inter_subset_left.trans hcover) (by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (hdis.subset ⟨hx.1.1, hx.2⟩).elim) with h | h
  · exact Or.inl (hcase hP hQ hcover hdis h)
  · exact Or.inr (hcase hQ hP (by simpa only [union_comm] using hcover)
      (by simpa only [inter_comm P Q] using hdis) h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.isConnected_sdiff_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    {D : Set E} (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) : IsConnected (K.space \ D) := by
  classical
  obtain ⟨r, hr⟩ := hD
  let A := closure (K.space \ D)
  let J := r '' stdSimplexBoundary 2
  have hmeet : D ∩ A = J := hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr hDK
  have hAS : A ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hcover : A ∪ D = K.space := by
    apply Subset.antisymm (union_subset hAS hDK)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inr hxD
    · exact Or.inl (subset_closure ⟨hx, hxD⟩)
  have hJ : IsConnected J := hr.isPLSphere_image_stdSimplexBoundary.isConnected
  have hA : IsConnected A := by
    refine ⟨hJ.nonempty.mono (hmeet.symm.subset.trans inter_subset_right), ?_⟩
    apply preconnected_left_of_closed_union isClosed_closure
      (show IsPLBall 2 D from ⟨r, hr⟩).isPolyhedron.isClosed (hcover.symm ▸ hconn.isPreconnected)
    rwa [inter_comm, hmeet]
  obtain ⟨T, hTfin, hTD⟩ := (show IsPLBall 2 D from ⟨r, hr⟩).isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT : IsPLBall 2 T.space := hTD.symm ▸ (show IsPLBall 2 D from ⟨r, hr⟩)
  obtain ⟨R, hRfin, hR, hRA, hRJ⟩ :=
    hK.exists_isCombinatorialManifoldWithBoundary_closure_sdiff_two
      hT.isCombinatorialManifoldWithBoundary (hTD.subset.trans hDK)
  let _ : Finite R.faces := hRfin.to_subtype
  rw [hTD] at hRA
  have hboundary : (boundaryComplex 2 T).space = J := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex T (hTD.symm ▸ hr),
      simplexBoundary_stdVertices_space]
  rw [hboundary] at hRJ
  have hRconn : IsConnected R.space := hRA.symm ▸ hA
  have hcore := hR.isConnected_sdiff_boundaryComplex_space hRconn
  rw [hRA, hRJ] at hcore
  have heq : A \ J = K.space \ D := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨hAS hx.1, fun hxD => hx.2 (hmeet.subset ⟨hxD, hx.1⟩)⟩
    · intro x hx
      exact ⟨subset_closure hx, fun hxJ => hx.2 (hmeet.symm.subset hxJ).1⟩
  exact heq ▸ hcore

theorem IsCombinatorialManifold.inter_eq_disk_of_frontier_inter_subset
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    {C D : Set E} (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) (hDC : D ⊆ C)
    (hfront : frontier C ∩ K.space ⊆ D) (hout : (K.space \ C).Nonempty) :
    K.space ∩ C = D := by
  have hc := (hK.isConnected_sdiff_disk K hconn hD hDK).isPreconnected
  have havoid : Disjoint (K.space \ D) (frontier Cᶜ) := by
    rw [frontier_compl]
    exact disjoint_left.mpr fun x hx hxC => hx.2 (hfront ⟨hxC, hx.1⟩)
  obtain ⟨x, hxK, hxC⟩ := hout
  have hsub : K.space \ D ⊆ Cᶜ := IsPreconnected.subset_of_disjoint_frontier hc
    ⟨x, ⟨hxK, fun hxD => hxC (hDC hxD)⟩, hxC⟩ havoid
  apply Subset.antisymm
  · intro y hy
    by_contra hyD
    exact hsub ⟨hy.1, hyD⟩ hy.2
  · exact subset_inter hDK hDC

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_surface_inessential_disk_filling_in_solid_torus
    (S K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite S.faces] [Finite K.faces]
    (hS : IsCombinatorialManifoldWithBoundary 3 S) (hsolid : IsTopologicalSolidTorus S.space)
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hKS : K.space ⊆ interior S.space) (hgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto K.space S.space)
    {D E : Set (EuclideanSpace ℝ (Fin 3))}
    {d e : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (he : IsPLHomeomorphOn e (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) E)
    (hends : e '' stdSimplexBoundary 2 = d '' stdSimplexBoundary 2)
    (hDS : D ⊆ interior S.space) (hEK : E ⊆ K.space)
    (htrace : D ∩ K.space = d '' stdSimplexBoundary 2) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsPLBall 3 C ∧ C ⊆ interior S.space ∧
      frontier C = D ∪ E ∧ K.space ∩ C = E ∧ closure (frontier C \ K.space) = D := by
  have hJD : d '' stdSimplexBoundary 2 ⊆ D :=
    hd.image_eq ▸ image_mono (fun _ hx => hx.1)
  have hJE : d '' stdSimplexBoundary 2 ⊆ E := by
    rw [← hends]
    exact he.image_eq ▸ image_mono (fun _ hx => hx.1)
  have hinter : D ∩ E = d '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · exact fun x hx => htrace.subset ⟨hx.1, hEK hx.2⟩
    · exact subset_inter hJD hJE
  have hsphere := isPLSphere_union_of_inter_eq_image_stdSimplexBoundary hd he hinter hends
  obtain ⟨C, hC, hfront, hCS⟩ := hsolid.exists_isPLBall_subset_of_sphere hS hsphere
    ((union_subset hDS (hEK.trans hKS)).trans interior_subset)
  have hCint : C ⊆ interior S.space := by
    intro x hx
    by_cases hxi : x ∈ interior C
    · exact interior_mono hCS hxi
    · have hxf : x ∈ frontier C := ⟨subset_closure hx, hxi⟩
      exact union_subset hDS (hEK.trans hKS) (hfront.subset hxf)
  have hEC : E ⊆ C :=
    subset_union_right.trans (hfront.symm.subset.trans hC.isPolyhedron.isClosed.frontier_subset)
  have hout : (K.space \ C).Nonempty := by
    by_contra hn
    have hKC : K.space ⊆ C := by
      intro x hx
      by_contra hxC
      exact hn ⟨x, hx, hxC⟩
    obtain ⟨r, hr⟩ := hC
    exact hsolid.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn
      (isPLCellOn_id_of_isPLBall hr) hCS hconn.nonempty hKC hgen
  have hfrontK : frontier C ∩ K.space ⊆ E := by
    rw [hfront]
    rintro x ⟨hxD | hxE, hxK⟩
    · exact hJE (htrace.subset ⟨hxD, hxK⟩)
    · exact hxE
  have hmeet := hK.inter_eq_disk_of_frontier_inter_subset K hconn ⟨e, he⟩ hEK hEC hfrontK hout
  have hdiff : frontier C \ K.space = D \ d '' stdSimplexBoundary 2 := by
    rw [hfront]
    ext x
    constructor
    · rintro ⟨hxD | hxE, hxK⟩
      · exact ⟨hxD, fun hxJ => hxK (htrace.symm.subset hxJ).2⟩
      · exact (hxK (hEK hxE)).elim
    · intro hx
      exact ⟨Or.inl hx.1, fun hxK => hx.2 (htrace.subset ⟨hx.1, hxK⟩)⟩
  refine ⟨C, hC, hCint, hfront, hmeet, ?_⟩
  rw [hdiff]
  exact hd.closure_sdiff_image_stdSimplexBoundary

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_strict_surface_trace_reduction_of_inessential_disk
    (S K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite S.faces] [Finite K.faces] [Finite L.faces]
    (hS : IsCombinatorialManifoldWithBoundary 3 S) (hsolid : IsTopologicalSolidTorus S.space)
    (hK : IsCombinatorialManifold 2 K) (hL : IsCombinatorialManifold 2 L)
    (hconn : IsConnected K.space) (hKS : K.space ⊆ interior S.space)
    (hgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto K.space S.space)
    {ι : Type*} [Finite ι] {J : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hJ : ∀ j, IsPLSphere 1 (J j)) (hdis : Pairwise fun j k => Disjoint (J j) (J k))
    (htrace : K.space ∩ L.space = ⋃ j, J j) (i : ι)
    {D E : Set (EuclideanSpace ℝ (Fin 3))}
    {d e : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (he : IsPLHomeomorphOn e (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) E)
    (hdJ : d '' stdSimplexBoundary 2 = J i) (heJ : e '' stdSimplexBoundary 2 = J i)
    (hDS : D ⊆ L.space ∩ interior S.space) (hEK : E ⊆ K.space)
    (hDK : D ∩ K.space = J i) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (I : Set ι),
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id (interior S.space)ᶜ ∧
      Nat.card I < Nat.card ι ∧ Φ '' K.space ∩ L.space = ⋃ j : I, J j.1 := by
  have hJK (j : ι) : J j ⊆ K.space :=
    fun _ hx => (htrace.superset (mem_iUnion.mpr ⟨j, hx⟩)).1
  obtain ⟨I, hcard, hrest, -, hclosed⟩ :=
    hK.exists_strict_trace_subfamily_after_disk K i he heJ hEK hJ hJK hdis
  obtain ⟨C, hC, hCS, hfront, hmeet, hcap⟩ :=
    exists_surface_inessential_disk_filling_in_solid_torus S K hS hsolid hK hconn hKS hgen
      hd he (heJ.trans hdJ.symm) (hDS.trans inter_subset_right) hEK (hDK.trans hdJ.symm)
  have hdiff : (K.space \ C) ∩ L.space = (⋃ j, J j) \ E := by
    rw [← htrace, ← hmeet]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have hEC : K.space ∩ C ⊆ frontier C := by
    rw [hmeet, hfront]
    exact subset_union_right
  have hball : IsPLBall 2 (K.space ∩ C) := hmeet.symm ▸ ⟨e, he⟩
  obtain ⟨Φ, hΦ, hfix, -, hnew⟩ := hC.exists_relative_surface_disk_cancellation
    K L hK hL hball hEC (hcap ▸ hDS.trans inter_subset_left)
      (hdiff.symm ▸ hclosed) isOpen_interior hCS
  exact ⟨Φ, I, hΦ, hfix, hcard, hnew.trans (hdiff.trans hrest)⟩

end DifferentialGeometry.Topology.PiecewiseLinear

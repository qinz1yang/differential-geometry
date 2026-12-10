module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.Manifold.Boundary.DefiningCollar
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding

public section

open Set Topology Manifold
open DifferentialGeometry.Geometry.Boundary.Model
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem exists_collar_of_isSmoothEmbedding_boundary
    {n : ℕ} {E H M N : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
    [Fact (Module.finrank ℝ E = n)]
    [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] [Nonempty N]
    (f : N → M)
    (hf : IsSmoothEmbedding J (𝓡∂ (n + 1)) ∞ f)
    (hfr : range f ⊆ (𝓡∂ (n + 1)).boundary M) :
    ∃ (a : ℝ) (V : Set M) (θ : M → N × ℝ) (Θ : N × ℝ → M),
      0 < a ∧ IsOpen V ∧ range f ⊆ V ∧
      θ '' V = univ ×ˢ Ico (0 : ℝ) a ∧
      Θ '' (univ ×ˢ Ico (0 : ℝ) a) = V ∧
      (∀ m ∈ V, Θ (θ m) = m) ∧
      (∀ p : N × ℝ, p.2 ∈ Ico (0 : ℝ) a → θ (Θ p) = p) ∧
      (∀ x : N, Θ (x, 0) = f x) ∧
      ContMDiffOn (𝓡∂ (n + 1)) (J.prod 𝓘(ℝ, ℝ)) ∞ θ V ∧
      ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ Θ
        (univ ×ˢ Ico (0 : ℝ) a) ∧
      Continuous Θ := by
  classical
  obtain ⟨r, -, -, -, a, ha, c, -, hcs, hc0, -, -, Y, hY, dc, hdc⟩ :=
    DifferentialGeometry.Manifold.Boundary.exists_definingFunction_sublevel_collar
      (n := n) (M := M)
  let _ : Fact ((0 : ℝ) < a) := ⟨ha⟩
  let B := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (𝓡∂ (n + 1)) M
  let fB : N → B := fun x => ⟨f x, hfr ⟨x, rfl⟩⟩
  have hfBs : ContMDiff J (HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))) ∞ fB :=
    (DifferentialGeometry.Manifold.Boundary.contMDiff_boundary_iff le_rfl).mpr hf.contMDiff
  have hfBinj : Function.Injective fB := fun x y h =>
    hf.isEmbedding.injective (congrArg Subtype.val h)
  have hincl : ContMDiff (HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))) (𝓡∂ (n + 1)) ∞
      (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion (𝓡∂ (n + 1)) M) := DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusion_contMDiff
  have hmf : ∀ x, Function.Injective
      (mfderiv J (HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))) fB x) := by
    intro x v w hvw
    have h1 := DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      J (𝓡∂ (n + 1)) f x (hf.isImmersion.isImmersionAt x)
    have hcomp : mfderiv J (𝓡∂ (n + 1))
        (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion (𝓡∂ (n + 1)) M ∘ fB) x =
        (mfderiv (HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))) (𝓡∂ (n + 1))
          (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion (𝓡∂ (n + 1)) M) (fB x)).comp
          (mfderiv J (HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))) fB x) :=
      mfderiv_comp x ((hincl (fB x)).mdifferentiableAt (by simp))
        ((hfBs x).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv J (𝓡∂ (n + 1))
      (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion (𝓡∂ (n + 1)) M ∘ fB) x) at h1
    rw [hcomp, ContinuousLinearMap.coe_comp] at h1
    exact h1.of_comp hvw
  have hdim : Module.finrank ℝ E =
      Module.finrank ℝ (HasSmoothBoundary.boundaryE (I := 𝓡∂ (n + 1))) := by
    have h := HasSmoothBoundary.finrank_boundaryE_succ (I := 𝓡∂ (n + 1))
    have hAmb : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
    rw [hAmb] at h
    have hE : Module.finrank ℝ E = n := Fact.out
    omega
  obtain ⟨Vb, Φ, hVb, hΦ, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      fB hfBs hfBinj hmf hdim
  let g : B → N := fun b => if h : b ∈ Vb then Φ.symm ⟨b, h⟩ else Classical.arbitrary N
  have hfBV : ∀ x, fB x ∈ Vb := fun x => by
    rw [← SetLike.mem_coe, hVb]
    exact ⟨x, rfl⟩
  have hg : ∀ x, g (fB x) = x := by
    intro x
    have hΦx : Φ x = ⟨fB x, hfBV x⟩ := Subtype.ext (hΦ x)
    simp only [g, dite_eq_left (hfBV x), ← hΦx, Diffeomorph.symm_apply_apply]
  have hgfB : ∀ b (hb : b ∈ Vb), fB (g b) = b := by
    intro b hb
    have hΦb : Φ (g b) = ⟨b, hb⟩ := by
      simp only [g, dite_eq_left hb, Diffeomorph.apply_symm_apply]
    exact (hΦ (g b)).symm.trans (congrArg Subtype.val hΦb)
  have hgs : ∀ b ∈ Vb, ContMDiffAt (HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))) J ∞ g b := by
    intro b hb
    have hres : (fun x : Vb => g x) = Φ.symm := by
      funext x
      simp only [g, dite_eq_left x.2]
    have h := Φ.symm.contMDiff ⟨b, hb⟩
    rw [← hres] at h
    exact contMDiffAt_subtype_iff.mp h
  let F : B × Icc (0 : ℝ) a → N × ℝ :=
    fun q => (g q.1, (q.2 : ℝ))
  have hFs : ∀ q : B × Icc (0 : ℝ) a, q.1 ∈ Vb →
      ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))).prod (𝓡∂ 1))
        (J.prod 𝓘(ℝ, ℝ)) ∞ F q := by
    intro q hq
    have h1 : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))).prod (𝓡∂ 1))
        J ∞ (fun q : B × Icc (0 : ℝ) a => g q.1) q :=
      (hgs q.1 hq).comp q contMDiffAt_fst
    have h2 : ContMDiffAt ((HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))).prod (𝓡∂ 1))
        𝓘(ℝ, ℝ) ∞ (fun q : B × Icc (0 : ℝ) a => (q.2 : ℝ)) q :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
    exact h1.prodMk h2
  let θ : M → N × ℝ :=
    fun m => if h : m ∈ Y then F (dc.symm ⟨m, h⟩).val else (Classical.arbitrary N, 0)
  let Θ : N × ℝ → M :=
    fun p => c (fB p.1, projIcc 0 a ha.le p.2)
  let V : Set M := c '' {q : B × Icc (0 : ℝ) a | q.1 ∈ Vb ∧ (q.2 : ℝ) < a}
  have hcU : ∀ q : B × Icc (0 : ℝ) a, ∀ hq : (q.2 : ℝ) < a,
      ∃ hY : c q ∈ Y, dc.symm ⟨c q, hY⟩ = ⟨q, hq⟩ := by
    intro q hq
    have h := hdc ⟨q, hq⟩
    refine ⟨h ▸ (dc ⟨q, hq⟩).2, ?_⟩
    have he : (⟨c q, h ▸ (dc ⟨q, hq⟩).2⟩ : Y) = dc ⟨q, hq⟩ := Subtype.ext h.symm
    rw [he, Diffeomorph.symm_apply_apply]
  have hθc : ∀ q : B × Icc (0 : ℝ) a, (q.2 : ℝ) < a → θ (c q) = F q := by
    intro q hq
    obtain ⟨hY, hsymm⟩ := hcU q hq
    simp only [θ, dite_eq_left hY, hsymm]
  have hVeq : V = Subtype.val '' (dc '' {p | p.val.1 ∈ Vb}) := by
    ext m
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨dc ⟨q, hq2⟩, ⟨⟨q, hq2⟩, hq1, rfl⟩, hdc _⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.val, ⟨hp, p.2⟩, (hdc p).symm⟩
  have hVopen : IsOpen V := by
    rw [hVeq]
    exact Y.isOpen.isOpenMap_subtype_val _ (dc.toHomeomorph.isOpenMap _
      (Vb.isOpen.preimage (continuous_fst.comp continuous_subtype_val)))
  have hfrV : range f ⊆ V := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(fB x, ⟨0, le_rfl, ha.le⟩), ⟨hfBV x, ha⟩, hc0 (fB x)⟩
  have hproj : ∀ x : ℝ, x ∈ Ico (0 : ℝ) a → (projIcc 0 a ha.le x : ℝ) = x := by
    intro x hx
    rw [projIcc_of_mem]
    exact ⟨hx.1, hx.2.le⟩
  have hθV : θ '' V = univ ×ˢ Ico (0 : ℝ) a := by
    ext p
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hm
      rw [hθc q hq2]
      exact ⟨mem_univ _, ⟨q.2.2.1, hq2⟩⟩
    · rintro ⟨-, hp⟩
      have hq2 : ((fB p.1, projIcc 0 a ha.le p.2) : B × Icc (0 : ℝ) a).2.val < a := by
        change (projIcc 0 a ha.le p.2 : ℝ) < a
        rw [hproj p.2 hp]
        exact hp.2
      refine ⟨Θ p, ⟨(fB p.1, projIcc 0 a ha.le p.2), ⟨hfBV _, hq2⟩, rfl⟩, ?_⟩
      change θ (c (fB p.1, projIcc 0 a ha.le p.2)) = p
      rw [hθc _ hq2]
      change (g (fB p.1), (projIcc 0 a ha.le p.2 : ℝ)) = p
      rw [hg, hproj p.2 hp]
  have hΘV : Θ '' (univ ×ˢ Ico (0 : ℝ) a) = V := by
    ext m
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hq2 : ((fB p.1, projIcc 0 a ha.le p.2) : B × Icc (0 : ℝ) a).2.val < a := by
        change (projIcc 0 a ha.le p.2 : ℝ) < a
        rw [hproj p.2 hp.2]
        exact hp.2.2
      exact ⟨(fB p.1, projIcc 0 a ha.le p.2), ⟨hfBV _, hq2⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨(g q.1, (q.2 : ℝ)), ⟨mem_univ _, ⟨q.2.2.1, hq2⟩⟩, ?_⟩
      change c (fB (g q.1), projIcc 0 a ha.le (q.2 : ℝ)) = c q
      rw [hgfB q.1 hq1]
      congr 1
      exact Prod.ext rfl (Subtype.ext (hproj (q.2 : ℝ) ⟨q.2.2.1, hq2⟩))
  have hΘθ : ∀ m ∈ V, Θ (θ m) = m := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rw [hθc q hq2]
    change c (fB (g q.1), projIcc 0 a ha.le (q.2 : ℝ)) = c q
    rw [hgfB q.1 hq1]
    congr 1
    exact Prod.ext rfl (Subtype.ext (hproj (q.2 : ℝ) ⟨q.2.2.1, hq2⟩))
  have hθΘ : ∀ p : N × ℝ, p.2 ∈ Ico (0 : ℝ) a → θ (Θ p) = p := by
    intro p hp
    have hq2 : ((fB p.1, projIcc 0 a ha.le p.2) : B × Icc (0 : ℝ) a).2.val < a := by
      change (projIcc 0 a ha.le p.2 : ℝ) < a
      rw [hproj p.2 hp]
      exact hp.2
    change θ (c (fB p.1, projIcc 0 a ha.le p.2)) = p
    rw [hθc _ hq2]
    change (g (fB p.1), (projIcc 0 a ha.le p.2 : ℝ)) = p
    rw [hg, hproj p.2 hp]
  have hzero : ∀ x : N, Θ (x, 0) = f x := by
    intro x
    change c (fB x, projIcc 0 a ha.le 0) = f x
    rw [projIcc_left]
    exact hc0 (fB x)
  have hθs : ContMDiffOn (𝓡∂ (n + 1)) (J.prod 𝓘(ℝ, ℝ)) ∞ θ V := by
    intro m hm
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hm
    obtain ⟨hY, hsymm⟩ := hcU q hq2
    apply ContMDiffAt.contMDiffWithinAt
    have hres : (fun x : Y => θ x) = F ∘ Subtype.val ∘ dc.symm := by
      funext x
      simp only [θ, dite_eq_left x.2, Function.comp_apply]
    have h : ContMDiffAt (𝓡∂ (n + 1)) (J.prod 𝓘(ℝ, ℝ)) ∞ (fun x : Y => θ x)
        ⟨c q, hY⟩ := by
      rw [hres]
      have hq' : (dc.symm ⟨c q, hY⟩).val = q := by rw [hsymm]
      refine ContMDiffAt.comp (I' := (HasSmoothBoundary.boundaryI (I := 𝓡∂ (n + 1))).prod (𝓡∂ 1))
        _ ?_ (contMDiff_subtype_val.contMDiffAt.comp _ (dc.symm.contMDiff _))
      rw [Function.comp_apply, hq']
      exact hFs q hq1
    exact contMDiffAt_subtype_iff.mp h
  have hΘs : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ Θ
      (univ ×ˢ Ico (0 : ℝ) a) := by
    have hpr : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞
        (fun p : N × ℝ => projIcc 0 a ha.le p.2) (univ ×ˢ Ico (0 : ℝ) a) :=
      contMDiffOn_projIcc.comp contMDiff_snd.contMDiffOn fun p hp =>
        ⟨hp.2.1, hp.2.2.le⟩
    exact hcs.comp_contMDiffOn ((hfBs.comp_contMDiffOn contMDiff_fst.contMDiffOn).prodMk hpr)
  have hΘc : Continuous Θ :=
    c.continuous.comp ((hfBs.continuous.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  exact ⟨a, V, θ, Θ, ha, hVopen, hfrV, hθV, hΘV, hΘθ, hθΘ, hzero, hθs, hΘs, hΘc⟩

end DifferentialGeometry.Topology

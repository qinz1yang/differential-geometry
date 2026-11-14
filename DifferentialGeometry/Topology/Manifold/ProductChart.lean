module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import DifferentialGeometry.Topology.Ehresmann.LocalTriviality
public import DifferentialGeometry.Topology.Embedding.Lift
public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

noncomputable section

open Set Function Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Topology.Ehresmann

private theorem isSmoothEmbedding_univBall {k : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin k))]
    (c : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : 0 < ε) :
    IsSmoothEmbedding (𝓡 k) (𝓡 k) ∞ (OpenPartialHomeomorph.univBall c ε) ∧
      range (OpenPartialHomeomorph.univBall c ε) = ball c ε := by
  set e := OpenPartialHomeomorph.univBall c ε
  have hsrc : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have htgt : e.target = ball c ε := OpenPartialHomeomorph.univBall_target _ hε
  have hrange : range e = ball c ε := by
    rw [← image_univ, ← hsrc, e.image_source_eq_target, htgt]
  have hesm : ContDiff ℝ ∞ e := OpenPartialHomeomorph.contDiff_univBall
  have heb : ∀ x, e x ∈ ball c ε := fun x => hrange ▸ mem_range_self x
  have hesymm : ContDiffOn ℝ ∞ e.symm (ball c ε) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hinj : ∀ x, Injective (fderiv ℝ e x) := by
    intro x
    have hde : DifferentiableAt ℝ e x := (hesm.differentiable (by simp)) x
    have hs : DifferentiableAt ℝ e.symm (e x) :=
      (hesymm.differentiableOn (by simp) (e x) (heb x)).differentiableAt
        (isOpen_ball.mem_nhds (heb x))
    have h2 : HasFDerivAt (e.symm ∘ e) ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) x :=
      (hs.hasFDerivAt).comp x hde.hasFDerivAt
    have h3 : (e.symm ∘ e) = id := funext fun z => e.left_inv (by rw [hsrc]; trivial)
    rw [h3] at h2
    have hinv : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ _ :=
      h2.fderiv.symm.trans fderiv_id
    intro u v huv
    have h4 := congrArg (fun L => L u) hinv
    have h5 := congrArg (fun L => L v) hinv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h4 h5
    rw [← h4, ← h5]
    exact congrArg (fderiv ℝ e.symm (e x)) huv
  refine ⟨isSmoothEmbedding_of_injective_mfderiv_of_interior (by decide) hesm.contMDiff
    (OpenPartialHomeomorph.isOpenEmbedding e hsrc).toIsEmbedding
    (fun x => by rw [mfderiv_eq_fderiv]; exact hinj x)
    (fun _ => BoundarylessManifold.isInteriorPoint), hrange⟩

private theorem restrict_proper_submersion
    {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {U : Set M} (hU : IsOpen U) {O : Set F} (hO : IsOpen O)
    {f : M → F} (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U) (hmaps : ∀ x ∈ U, f x ∈ O)
    (hreg : ∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, F) f x))
    (hprop : ∀ K ⊆ O, IsCompact K → IsCompact {x | x ∈ U ∧ f x ∈ K})
    (hsurj : ∀ y ∈ O, ∃ x ∈ U, f x = y) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun x : (⟨U, hU⟩ : TopologicalSpace.Opens M) =>
        (⟨f x, hmaps x x.2⟩ : (⟨O, hO⟩ : TopologicalSpace.Opens F))) ∧
      IsProperMap (fun x : (⟨U, hU⟩ : TopologicalSpace.Opens M) =>
        (⟨f x, hmaps x x.2⟩ : (⟨O, hO⟩ : TopologicalSpace.Opens F))) ∧
      Surjective (fun x : (⟨U, hU⟩ : TopologicalSpace.Opens M) =>
        (⟨f x, hmaps x x.2⟩ : (⟨O, hO⟩ : TopologicalSpace.Opens F))) ∧
      ∀ x, Surjective (mfderiv I 𝓘(ℝ, F) (fun x : (⟨U, hU⟩ : TopologicalSpace.Opens M) =>
        (⟨f x, hmaps x x.2⟩ : (⟨O, hO⟩ : TopologicalSpace.Opens F))) x) := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  let W : TopologicalSpace.Opens F := ⟨O, hO⟩
  let fW : V → W := fun x => ⟨f x, hmaps x x.2⟩
  have hfV : ContMDiff I 𝓘(ℝ, F) ∞ (fun x : V => f x) :=
    hf.comp_contMDiff (contMDiff_subtype_val (I := I)) (fun y => y.2)
  have hsm : ContMDiff I 𝓘(ℝ, F) ∞ fW :=
    (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff W fW).mp hfV
  refine ⟨hsm, ?_, fun y => ?_, fun x => ?_⟩
  · rw [_root_.isProperMap_iff_isCompact_preimage]
    refine ⟨hsm.continuous, fun K hK => ?_⟩
    have hK' : IsCompact ((Subtype.val : W → F) '' K) := hK.image continuous_subtype_val
    have hsub : (Subtype.val : W → F) '' K ⊆ O := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hprop _ hsub hK' using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, fW y, hy, rfl⟩
    · rintro ⟨hx, z, hz, hzx⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have : fW ⟨x, hx⟩ = z := Subtype.ext hzx.symm
      change fW ⟨x, hx⟩ ∈ K
      rw [this]
      exact hz
  · obtain ⟨x, hx, hfx⟩ := hsurj y.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  · have h1 := DifferentialGeometry.mfderiv_subtypeVal_comp (I := I) (J := 𝓘(ℝ, F)) fW x
    have h2 := DifferentialGeometry.mfderiv_restrict_open (I := I) (J := 𝓘(ℝ, F)) f V x
    change Surjective (mfderiv I 𝓘(ℝ, F) fW x)
    rw [← h1]
    change Surjective (mfderiv I 𝓘(ℝ, F) (fun z : V => f z) x)
    rw [h2]
    exact hreg x.1 x.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HN : Type} [TopologicalSpace HN] {I : ModelWithCorners ℝ E HN} [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold I ∞ N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N]

theorem exists_smoothProductChart_of_proper_submersion {k : ℕ} (hk : 0 < k)
    (hdim : k < Module.finrank ℝ E)
    {EF : Type} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    {HF : Type} [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF) [IF.Boundaryless]
    {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
    (g : N → EuclideanSpace ℝ (Fin k)) (hg : ContMDiff I (𝓡 k) ∞ g)
    (U : Set N) (hU : IsOpen U) {b₀ : EuclideanSpace ℝ (Fin k)} {ε : ℝ} (hε : 0 < ε)
    (hmaps : ∀ x ∈ U, g x ∈ ball b₀ ε)
    (hreg : ∀ x ∈ U, Surjective (mfderiv I (𝓡 k) g x))
    (hprop : ∀ K ⊆ ball b₀ ε, IsCompact K → IsCompact {x | x ∈ U ∧ g x ∈ K})
    (hsurj : ∀ b ∈ ball b₀ ε, ∃ x ∈ U, g x = b)
    (ψ : F → N) (hψ : IsSmoothEmbedding IF I ∞ ψ) (hψr : range ψ = U ∩ g ⁻¹' {b₀}) :
    ∃ ε' : ℝ, 0 < ε' ∧ ball b₀ ε' ⊆ ball b₀ ε ∧
      ∃ Φ : EuclideanSpace ℝ (Fin k) × F → N,
        IsSmoothEmbedding ((𝓡 k).prod IF) I ∞ Φ ∧
        range Φ = U ∩ g ⁻¹' ball b₀ ε' ∧
        ∀ x z, g (Φ (x, z)) = OpenPartialHomeomorph.univBall b₀ ε' x := by
  classical
  have : Nonempty (Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))) :=
    ⟨⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hk)
  let V : TopologicalSpace.Opens N := ⟨U, hU⟩
  let O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k)) := ⟨ball b₀ ε, isOpen_ball⟩
  have : LocallyCompactSpace V := hU.locallyCompactSpace
  obtain ⟨hsm, hproper, -, hregW⟩ :=
    restrict_proper_submersion (I := I) hU isOpen_ball hg.contMDiffOn hmaps hreg hprop hsurj
  let fW : V → O := fun x => ⟨g x, hmaps x x.2⟩
  let y₀ : O := ⟨b₀, mem_ball_self hε⟩
  obtain ⟨Q, hy, Θ, hΘf, -⟩ := ehresmann_local_triviality (J := 𝓡 k) fW hsm hproper hregW y₀
  have hregF : ∀ x, fW x = y₀ → Surjective (mfderiv I (𝓡 k) fW x) := fun x _ => hregW x
  let _ := regularFiberChartedSpace fW y₀ hsm hregF
  have := regularFiberIsManifold fW y₀ hsm hregF
  have hincl : IsSmoothEmbedding
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) → ℝ) I ∞
      (Subtype.val ∘ Subtype.val : {x : V // fW x = y₀} → N) := by
    have h1 : IsSmoothEmbedding
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) → ℝ) I ∞
        (Subtype.val : {x : V // fW x = y₀} → V) :=
      isSmoothEmbedding_of_injective_mfderiv_of_interior (by decide)
        (contMDiff_regularFiberInclusion fW y₀ hsm hregF) IsEmbedding.subtypeVal
        (mfderiv_regularFiberInclusion_injective fW y₀ hsm hregF)
        (fun _ => BoundarylessManifold.isInteriorPoint)
    exact (IsSmoothEmbedding.of_opens V).comp h1 (by decide)
  have hrange_sub : range ψ ⊆ range (Subtype.val ∘ Subtype.val : {x : V // fW x = y₀} → N) := by
    rw [hψr]
    rintro x ⟨hxU, hxb⟩
    exact ⟨⟨⟨x, hxU⟩, Subtype.ext hxb⟩, rfl⟩
  let ψ' := hincl.lift ψ hrange_sub
  have hψ'emb : IsSmoothEmbedding IF
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) → ℝ) ∞ ψ' :=
    hincl.isSmoothEmbedding_lift hψ (by decide) hrange_sub
  have hψ'surj : ∀ z : {x : V // fW x = y₀}, ∃ w, ψ' w = z := by
    intro z
    have hz : (z.1.1 : N) ∈ range ψ := by
      rw [hψr]
      exact ⟨z.1.2, congrArg Subtype.val z.2⟩
    obtain ⟨w, hw⟩ := hz
    refine ⟨w, hincl.isEmbedding.injective ?_⟩
    exact (hincl.comp_lift hrange_sub w).trans hw
  obtain ⟨ε', hε', hballQ⟩ : ∃ ε' > 0,
      ball b₀ ε' ⊆ (Subtype.val : O → EuclideanSpace ℝ (Fin k)) '' (Q : Set O) := by
    have hopen : IsOpen ((Subtype.val : O → EuclideanSpace ℝ (Fin k)) '' (Q : Set O)) :=
      O.2.isOpenMap_subtype_val _ Q.isOpen
    have hmem : b₀ ∈ (Subtype.val : O → EuclideanSpace ℝ (Fin k)) '' (Q : Set O) :=
      ⟨y₀, hy, rfl⟩
    exact Metric.isOpen_iff.mp hopen b₀ hmem
  have hQε : (Subtype.val : O → EuclideanSpace ℝ (Fin k)) '' (Q : Set O) ⊆ ball b₀ ε := by
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  obtain ⟨hcEmb, hcrange⟩ := isSmoothEmbedding_univBall b₀ hε'
  let j : Q → EuclideanSpace ℝ (Fin k) := Subtype.val ∘ Subtype.val
  have hj : IsSmoothEmbedding (𝓡 k) (𝓡 k) ∞ j :=
    (IsSmoothEmbedding.of_opens (I := 𝓡 k) O).comp (IsSmoothEmbedding.of_opens (I := 𝓡 k) Q)
      (by decide)
  have hcj : range (OpenPartialHomeomorph.univBall b₀ ε') ⊆ range j := by
    rw [hcrange]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hballQ hx
    exact ⟨⟨q, hq⟩, rfl⟩
  let ιQ := hj.lift (OpenPartialHomeomorph.univBall b₀ ε') hcj
  have hιQ : IsSmoothEmbedding (𝓡 k) (𝓡 k) ∞ ιQ := hj.isSmoothEmbedding_lift hcEmb (by decide) hcj
  have hjιQ : ∀ x, ((ιQ x : Q) : O).1 = OpenPartialHomeomorph.univBall b₀ ε' x :=
    fun x => hj.comp_lift hcj x
  let W : TopologicalSpace.Opens V := ⟨fW ⁻¹' (Q : Set O), Q.isOpen.preimage hsm.continuous⟩
  have hΘemb : IsSmoothEmbedding
      ((𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) → ℝ)).prod
        (𝓡 k)) I ∞ Θ :=
    isSmoothEmbedding_of_isLocalDiffeomorph_of_injective Θ.isLocalDiffeomorph Θ.injective
  have hΦ₂ : IsSmoothEmbedding (IF.prod (𝓡 k)) I ∞
      ((Subtype.val : V → N) ∘ (Subtype.val : W → V) ∘ Θ ∘ Prod.map ψ' ιQ) :=
    (IsSmoothEmbedding.of_opens V).comp ((IsSmoothEmbedding.of_opens (I := I) W).comp
      (hΘemb.comp (hψ'emb.prodMap hιQ) (by decide)) (by decide)) (by decide)
  have hswap : IsSmoothEmbedding ((𝓡 k).prod IF) (IF.prod (𝓡 k)) ∞
      (Prod.swap : EuclideanSpace ℝ (Fin k) × F → F × EuclideanSpace ℝ (Fin k)) :=
    isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      (Diffeomorph.prodComm (𝓡 k) IF (EuclideanSpace ℝ (Fin k)) F ∞).isLocalDiffeomorph
      (Diffeomorph.prodComm (𝓡 k) IF (EuclideanSpace ℝ (Fin k)) F ∞).injective
  have hgΘ : ∀ (z : F) (x : EuclideanSpace ℝ (Fin k)),
      g (((Θ (ψ' z, ιQ x) : W) : V) : N) = OpenPartialHomeomorph.univBall b₀ ε' x := by
    intro z x
    exact (congrArg Subtype.val (hΘf (ψ' z, ιQ x))).trans (hjιQ x)
  refine ⟨ε', hε', fun x hx => hQε (hballQ hx),
    ((Subtype.val : V → N) ∘ (Subtype.val : W → V) ∘ Θ ∘ Prod.map ψ' ιQ) ∘ Prod.swap,
    hΦ₂.comp hswap (by decide), ?_, fun x z => hgΘ z x⟩
  apply Set.ext
  intro p
  constructor
  · rintro ⟨⟨x, z⟩, rfl⟩
    refine ⟨(Θ (ψ' z, ιQ x)).1.2, ?_⟩
    change g (((Θ (ψ' z, ιQ x) : W) : V) : N) ∈ ball b₀ ε'
    rw [hgΘ z x, ← hcrange]
    exact mem_range_self x
  · rintro ⟨hpU, hpg⟩
    have hpg' : g p ∈ range (OpenPartialHomeomorph.univBall b₀ ε') := by
      rw [hcrange]
      exact hpg
    obtain ⟨x, hx⟩ := hpg'
    have hfv : fW ⟨p, hpU⟩ = ((ιQ x : Q) : O) := Subtype.ext (by rw [hjιQ x]; exact hx.symm)
    have hvW : (⟨p, hpU⟩ : V) ∈ W := by
      change fW ⟨p, hpU⟩ ∈ (Q : Set O)
      rw [hfv]
      exact (ιQ x).2
    let u : W := ⟨⟨p, hpU⟩, hvW⟩
    obtain ⟨z, hz⟩ := hψ'surj (Θ.symm u).1
    have hq : (Θ.symm u).2 = ιQ x := by
      have h := hΘf (Θ.symm u)
      rw [Diffeomorph.apply_symm_apply] at h
      exact Subtype.ext (h.symm.trans hfv)
    refine ⟨(x, z), ?_⟩
    have hpair : (ψ' z, ιQ x) = Θ.symm u := Prod.ext hz hq.symm
    change (((Θ (ψ' z, ιQ x) : W) : V) : N) = p
    rw [hpair, Diffeomorph.apply_symm_apply]

end DifferentialGeometry.Topology.Manifold

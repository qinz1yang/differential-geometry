module

public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Geometry.DifferentialForm.Poincare
public import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter CategoryTheory
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.DifferentialForm

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private theorem eventuallyEq_const_of_mvfderiv_eq_zero
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hdf : ∀ y ∈ U, ∀ v : TangentSpace I y,
      mvfderiv (I := I) f y v = 0) :
    f =ᶠ[𝓝 x] fun _ => f x := by
  let Uo : TopologicalSpace.Opens M := ⟨U, hU⟩
  let g : Uo → ℝ := fun y => f y
  have hfAt : ∀ y : Uo, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y := fun y =>
    (hf y y.2).contMDiffAt (hU.mem_nhds y.2)
  have hg_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := by
    intro y
    rw [contMDiffAt_subtype_iff (U := Uo) (f := f)]
    exact hfAt y
  have hg_diff : MDifferentiable I 𝓘(ℝ, ℝ) g :=
    hg_smooth.mdifferentiable (by simp)
  have hf_mfderiv : ∀ y : Uo, mfderiv I 𝓘(ℝ, ℝ) f y = 0 := by
    intro y
    ext v
    have hv := hdf y y.2 v
    rw [mvfderiv_real_eq_mfderiv] at hv
    exact (NormedSpace.fromTangentSpace (f y)).injective (by simpa using hv)
  have hg_zero : ∀ y : Uo, mfderiv I 𝓘(ℝ, ℝ) g y = 0 := by
    intro y
    have hfAt' : MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
      (hfAt y).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt I I (Subtype.val : Uo → M) y :=
      (contMDiff_subtype_val (I := I) (U := Uo) (n := ∞)).mdifferentiableAt (by simp)
    change mfderiv I 𝓘(ℝ, ℝ) (f ∘ Subtype.val) y = 0
    rw [mfderiv_comp (x := y) hfAt' hval]
    rw [hf_mfderiv y]
    simp
  have hg_local : IsLocallyConstant g :=
    isLocallyConstant_of_mfderiv_eq_zero (I := I) (M := Uo) hg_diff hg_zero
  have heq : g =ᶠ[𝓝 (⟨x, hxU⟩ : Uo)] fun _ => f x :=
    IsLocallyConstant.iff_eventually_eq g |>.1 hg_local (⟨x, hxU⟩ : Uo)
  have heqU : ∀ᶠ y : Uo in 𝓝 (⟨x, hxU⟩ : Uo), f y = f x := heq
  rw [nhds_subtype_eq_comap, eventually_comap] at heqU
  filter_upwards [heqU, hU.mem_nhds hxU] with y hy hyU
  exact hy ⟨y, hyU⟩ rfl

private def potentialPrelocal (alpha : DifferentialForm I M 1) :
    TopCat.PrelocalPredicate (X := TopCat.of M) (fun _ => ULift.{uM} ℝ) where
  pred {U} f :=
    ∃ F : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F U ∧
      (∀ y ∈ U, ∀ v : TangentSpace I y,
        mvfderiv (I := I) F y v = alpha y (fun _ : Fin 1 => v)) ∧
      ∀ y : U, f y = ULift.up (F y)
  res {U V} i f hf := by
    obtain ⟨F, hFsmooth, hFd, hFval⟩ := hf
    refine ⟨F, hFsmooth.mono i.le, ?_, ?_⟩
    · intro y hy v
      exact hFd y (i.le hy) v
    · intro y
      exact hFval ⟨y, i.le y.2⟩

private def potentialLocal (alpha : DifferentialForm I M 1) :
    TopCat.LocalPredicate (X := TopCat.of M) (fun _ => ULift.{uM} ℝ) :=
  (potentialPrelocal alpha).sheafify

omit [I.Boundaryless] in
private theorem potentialLocal_of_potentialOn
    (alpha : DifferentialForm I M 1) {U : TopologicalSpace.Opens (TopCat.of M)}
    (F : M → ℝ) (hFsmooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F U)
    (hFd : ∀ y ∈ U, ∀ v : TangentSpace I y,
      mvfderiv (I := I) F y v = alpha y (fun _ : Fin 1 => v)) :
    (potentialLocal alpha).pred (fun y : U => ULift.up (F y)) := by
  exact TopCat.PrelocalPredicate.sheafifyOf ⟨F, hFsmooth, hFd, fun _ => rfl⟩

private theorem potentialLocal_sub_eventuallyEq
    (alpha : DifferentialForm I M 1) {U : TopologicalSpace.Opens (TopCat.of M)}
    {f g : ∀ _ : U, ULift.{uM} ℝ} (hf : (potentialLocal alpha).pred f)
    (hg : (potentialLocal alpha).pred g) (x : U) :
    (fun y => (f y).down - (g y).down) =ᶠ[𝓝 x]
      fun _ => (f x).down - (g x).down := by
  obtain ⟨V, hxV, iV, hV⟩ := hf x
  obtain ⟨F, hFsmooth, hFd, hFval⟩ := hV
  obtain ⟨W, hxW, iW, hW⟩ := hg x
  obtain ⟨G, hGsmooth, hGd, hGval⟩ := hW
  have hFx : f x = ULift.up (F x) := by
    convert hFval ⟨x.1, hxV⟩ using 1
  have hGx : g x = ULift.up (G x) := by
    convert hGval ⟨x.1, hxW⟩ using 1
  let D : M → ℝ := F - G
  have hDsmooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ D (V ∩ W) :=
    (hFsmooth.mono inter_subset_left).sub (hGsmooth.mono inter_subset_right)
  have hDd : ∀ y ∈ (V : Set M) ∩ W, ∀ v : TangentSpace I y,
      mvfderiv (I := I) D y v = 0 := by
    intro y hy v
    have hFAt : MDifferentiableAt I 𝓘(ℝ, ℝ) F y :=
      (((hFsmooth y hy.1).contMDiffAt (V.isOpen.mem_nhds hy.1)).mdifferentiableAt
        (by simp))
    have hGAt : MDifferentiableAt I 𝓘(ℝ, ℝ) G y :=
      (((hGsmooth y hy.2).contMDiffAt (W.isOpen.mem_nhds hy.2)).mdifferentiableAt
        (by simp))
    rw [show D = F - G from rfl, mvfderiv_sub hFAt hGAt]
    change (mvfderiv (I := I) F y) v - (mvfderiv (I := I) G y) v = 0
    rw [hFd y hy.1 v, hGd y hy.2 v, sub_self]
  have hDlocal := eventuallyEq_const_of_mvfderiv_eq_zero
    (V.isOpen.inter W.isOpen) ⟨hxV, hxW⟩ hDsmooth hDd
  have hVnhds : {y : U | y.1 ∈ V} ∈ 𝓝 x :=
    (V.isOpen.preimage continuous_subtype_val).mem_nhds hxV
  have hWnhds : {y : U | y.1 ∈ W} ∈ 𝓝 x :=
    (W.isOpen.preimage continuous_subtype_val).mem_nhds hxW
  filter_upwards [continuousAt_subtype_val.eventually hDlocal, hVnhds, hWnhds]
    with y hDy hyV hyW
  have hFy : f y = ULift.up (F y) := by
    convert hFval ⟨y.1, hyV⟩ using 1
  have hGy : g y = ULift.up (G y) := by
    convert hGval ⟨y.1, hyW⟩ using 1
  have hFydown : (f y).down = F y := congrArg ULift.down hFy
  have hGydown : (g y).down = G y := congrArg ULift.down hGy
  have hFxdown : (f x).down = F x := congrArg ULift.down hFx
  have hGxdown : (g x).down = G x := congrArg ULift.down hGx
  rw [hFydown, hGydown, hFxdown, hGxdown]
  exact hDy

private theorem potentialLocal_sub_isLocallyConstant
    (alpha : DifferentialForm I M 1) {U : TopologicalSpace.Opens (TopCat.of M)}
    {f g : ∀ _ : U, ULift.{uM} ℝ} (hf : (potentialLocal alpha).pred f)
    (hg : (potentialLocal alpha).pred g) :
    IsLocallyConstant fun y => (f y).down - (g y).down :=
  IsLocallyConstant.iff_eventually_eq _ |>.2 fun x =>
    potentialLocal_sub_eventuallyEq alpha hf hg x

private theorem potentialLocal_eventuallyEq
    (alpha : DifferentialForm I M 1) {U : TopologicalSpace.Opens (TopCat.of M)}
    {f g : ∀ _ : U, ULift.{uM} ℝ} (hf : (potentialLocal alpha).pred f)
    (hg : (potentialLocal alpha).pred g) {x : U} (hx : f x = g x) :
    f =ᶠ[𝓝 x] g := by
  have hsub := potentialLocal_sub_eventuallyEq alpha hf hg x
  filter_upwards [hsub] with y hy
  apply ULift.ext
  have hxdown : (f x).down = (g x).down := congrArg ULift.down hx
  have hzero : (f x).down - (g x).down = 0 := sub_eq_zero.mpr hxdown
  exact sub_eq_zero.mp (hy.trans hzero)

private theorem potentialStalkToFiber_bijective
    (alpha : DifferentialForm I M 1) (halpha : isClosed alpha) (x : M) :
    Function.Bijective (TopCat.stalkToFiber (X := TopCat.of M)
      (potentialLocal (I := I) (M := M) alpha) x) := by
  constructor
  · apply TopCat.stalkToFiber_injective (X := TopCat.of M)
    intro U V fU hfU fV hfV hvalue
    let A : TopologicalSpace.Opens (TopCat.of M) := U.1 ⊓ V.1
    let xA : A := ⟨x, U.2, V.2⟩
    let fA : A → ULift.{uM} ℝ := fun z => fU ⟨z.1, z.2.1⟩
    let gA : A → ULift.{uM} ℝ := fun z => fV ⟨z.1, z.2.2⟩
    have hfA : (potentialLocal (I := I) (M := M) alpha).pred fA := by
      exact (potentialLocal (I := I) (M := M) alpha).res
        (TopologicalSpace.Opens.infLELeft _ _) fU hfU
    have hgA : (potentialLocal (I := I) (M := M) alpha).pred gA := by
      exact (potentialLocal (I := I) (M := M) alpha).res
        (TopologicalSpace.Opens.infLERight _ _) fV hfV
    have hxvalue : fA xA = gA xA := by
      simpa only [fA, gA, xA] using hvalue
    have hlocal := potentialLocal_eventuallyEq alpha hfA hgA hxvalue
    obtain ⟨S, hSeq, hSopen, hxS⟩ := mem_nhds_iff.mp hlocal
    let Wset : Set M := Subtype.val '' S
    have hWopen : IsOpen Wset := A.isOpen.isOpenMap_subtype_val S hSopen
    have hxW : x ∈ Wset := ⟨xA, hxS, rfl⟩
    let W : TopologicalSpace.OpenNhds (X := TopCat.of M) x :=
      ⟨⟨Wset, hWopen⟩, hxW⟩
    have hWU : (W.1 : Set M) ⊆ U.1 := by
      rintro y ⟨z, hz, rfl⟩
      exact z.2.1
    have hWV : (W.1 : Set M) ⊆ V.1 := by
      rintro y ⟨z, hz, rfl⟩
      exact z.2.2
    let iU : W ⟶ U := homOfLE hWU
    let iV : W ⟶ V := homOfLE hWV
    refine ⟨W, iU, iV, ?_⟩
    intro w
    obtain ⟨z, hzS, hzw⟩ := w.2
    have hzEq := hSeq hzS
    change fA z = gA z at hzEq
    let wu : U.1 := ⟨w.1, hWU w.2⟩
    let wv : V.1 := ⟨w.1, hWV w.2⟩
    let zu : U.1 := ⟨z.1, z.2.1⟩
    let zv : V.1 := ⟨z.1, z.2.2⟩
    have hwu : wu = zu := Subtype.ext hzw.symm
    have hwv : wv = zv := Subtype.ext hzw.symm
    have hzEq' : fU zu = fV zv := by
      simpa only [fA, gA, zu, zv] using hzEq
    change fU wu = fV wv
    exact (congrArg fU hwu).trans (hzEq'.trans (congrArg fV hwv).symm)
  · apply TopCat.stalkToFiber_surjective (X := TopCat.of M)
    intro t
    obtain ⟨U, F, hUopen, hxU, hFx, hFsmooth, hFd⟩ :=
      exists_local_potential alpha halpha x
    let O : TopologicalSpace.Opens (TopCat.of M) := ⟨U, hUopen⟩
    let N : TopologicalSpace.OpenNhds (X := TopCat.of M) x := ⟨O, hxU⟩
    let G : M → ℝ := F + fun _ => t.down
    have hGsmooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U :=
      hFsmooth.add contMDiffOn_const
    have hGd : ∀ y ∈ U, ∀ v : TangentSpace I y,
        mvfderiv (I := I) G y v = alpha y (fun _ : Fin 1 => v) := by
      intro y hy v
      have hFAt : MDifferentiableAt I 𝓘(ℝ, ℝ) F y :=
        (((hFsmooth y hy).contMDiffAt (hUopen.mem_nhds hy)).mdifferentiableAt
          (by simp))
      rw [show G = F + fun _ => t.down from rfl,
        mvfderiv_add hFAt (mdifferentiable_const (c := t.down)).mdifferentiableAt,
        mvfderiv_const, add_zero]
      exact hFd y hy v
    refine ⟨N, fun y : N.1 => ULift.up (G y),
      potentialLocal_of_potentialOn (I := I) (M := M) alpha G hGsmooth hGd, ?_⟩
    apply ULift.ext
    simp only [G, Pi.add_apply, hFx, zero_add]

private theorem potentialSectionEvaluation_bijective
    (alpha : DifferentialForm I M 1) {U : TopologicalSpace.Opens (TopCat.of M)}
    (hU : IsPreconnected (U : Set M)) (F : M → ℝ)
    (hFsmooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F U)
    (hFd : ∀ y ∈ U, ∀ v : TangentSpace I y,
      mvfderiv (I := I) F y v = alpha y (fun _ : Fin 1 => v))
    (x : M) (hxU : x ∈ U) :
    Function.Bijective
      (fun s : CategoryTheory.ToType
          ((TopCat.subsheafToTypes (potentialLocal (I := I) (M := M) alpha)).presheaf.obj
            (Opposite.op U)) => s.1 ⟨x, hxU⟩) := by
  constructor
  · intro s t hst
    apply Subtype.ext
    funext y
    apply ULift.ext
    let _ : PreconnectedSpace U := Subtype.preconnectedSpace hU
    have hconst := potentialLocal_sub_isLocallyConstant alpha s.2 t.2
    have hdiff := hconst.apply_eq_of_preconnectedSpace y ⟨x, hxU⟩
    have hxdown : (s.1 ⟨x, hxU⟩).down = (t.1 ⟨x, hxU⟩).down :=
      congrArg ULift.down hst
    exact sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr hxdown))
  · intro a
    let G : M → ℝ := F + fun _ => a.down - F x
    have hGsmooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U :=
      hFsmooth.add contMDiffOn_const
    have hGd : ∀ y ∈ U, ∀ v : TangentSpace I y,
        mvfderiv (I := I) G y v = alpha y (fun _ : Fin 1 => v) := by
      intro y hy v
      have hFAt : MDifferentiableAt I 𝓘(ℝ, ℝ) F y :=
        (((hFsmooth y hy).contMDiffAt (U.isOpen.mem_nhds hy)).mdifferentiableAt
          (by simp))
      rw [show G = F + fun _ => a.down - F x from rfl,
        mvfderiv_add hFAt (mdifferentiable_const (c := a.down - F x)).mdifferentiableAt,
        mvfderiv_const, add_zero]
      exact hFd y hy v
    let s : CategoryTheory.ToType
        ((TopCat.subsheafToTypes (potentialLocal (I := I) (M := M) alpha)).presheaf.obj
          (Opposite.op U)) :=
      ⟨fun y : U => ULift.up (G y),
        potentialLocal_of_potentialOn (I := I) (M := M) alpha G hGsmooth hGd⟩
    refine ⟨s, ?_⟩
    apply ULift.ext
    simp only [s, G, Pi.add_apply]
    ring

private theorem potentialEtaleSpace_isCoveringMap
    (alpha : DifferentialForm I M 1) (halpha : isClosed alpha) :
    IsCoveringMap
      (TopCat.Presheaf.EtaleSpace.base
        (F := (TopCat.subsheafToTypes
          (potentialLocal (I := I) (M := M) alpha)).presheaf)) := by
  let _ : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  apply TopCat.Presheaf.EtaleSpace.isCoveringMap_base
  intro x
  obtain ⟨U, F, hUopen, hxU, hFx, hFsmooth, hFd⟩ :=
    exists_local_potential alpha halpha x
  obtain ⟨V, hVU, hVopen, hxV, hVconnected⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance)
      x U (hUopen.mem_nhds hxU)
  let O : TopologicalSpace.Opens (TopCat.of M) := ⟨V, hVopen⟩
  refine ⟨O, hxV, ?_⟩
  intro y hyO
  have heval := potentialSectionEvaluation_bijective (I := I) (M := M) alpha
    hVconnected.isPreconnected F (hFsmooth.mono hVU)
    (fun z hz => hFd z (hVU hz)) y hyO
  have hstalk := potentialStalkToFiber_bijective (I := I) (M := M) alpha halpha y
  constructor
  · intro s t hst
    apply heval.injective
    have h := congrArg
      (TopCat.stalkToFiber (X := TopCat.of M)
        (potentialLocal (I := I) (M := M) alpha) y) hst
    rw [TopCat.stalkToFiber_germ, TopCat.stalkToFiber_germ] at h
    exact h
  · intro q
    let a := TopCat.stalkToFiber (X := TopCat.of M)
      (potentialLocal (I := I) (M := M) alpha) y q
    obtain ⟨s, hs⟩ := heval.surjective a
    refine ⟨s, hstalk.injective ?_⟩
    rw [TopCat.stalkToFiber_germ]
    exact hs

theorem exists_global_potential [SimplyConnectedSpace M]
    (alpha : DifferentialForm I M 1) (halpha : isClosed alpha) :
    ∃ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ x, ∀ v : TangentSpace I x,
        mvfderiv (I := I) f x v = alpha x (fun _ : Fin 1 => v) := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace H M
  let P := potentialLocal (I := I) (M := M) alpha
  let F := (TopCat.subsheafToTypes P).presheaf
  let x0 : M := Classical.arbitrary M
  obtain ⟨U0, f0, hU0open, hx0U0, hf0x, hf0smooth, hf0d⟩ :=
    exists_local_potential alpha halpha x0
  let O0 : TopologicalSpace.Opens (TopCat.of M) := ⟨U0, hU0open⟩
  let s0 : CategoryTheory.ToType (F.obj (Opposite.op O0)) :=
    ⟨fun y : O0 => ULift.up (f0 y),
      potentialLocal_of_potentialOn (I := I) (M := M) alpha f0 hf0smooth hf0d⟩
  let e0 : TopCat.Presheaf.EtaleSpace F :=
    ⟨x0, F.germ O0 x0 hx0U0 s0⟩
  have hcov : IsCoveringMap
      (TopCat.Presheaf.EtaleSpace.base (F := F)) :=
    potentialEtaleSpace_isCoveringMap (I := I) (M := M) alpha halpha
  obtain ⟨L, hL0, hLproj⟩ :=
    (hcov.existsUnique_continuousMap_lifts (ContinuousMap.id M) x0 e0 rfl).exists
  have hbase (x : M) : (L x).base = x := by
    have h := congrFun hLproj x
    simpa only [Function.comp_apply, ContinuousMap.coe_id, id_eq] using h
  let f : M → ℝ := fun x =>
    (TopCat.stalkToFiber P (L x).base (L x).germ).down
  have hlocal (x : M) :
      ∃ (V : Set M) (G : M → ℝ),
        And (IsOpen V) <| And (x ∈ V) <|
        And (ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G V) <|
        And (∀ y ∈ V, ∀ v : TangentSpace I y,
          mvfderiv (I := I) G y v = alpha y (fun _ : Fin 1 => v)) <|
        ∀ y ∈ V, f y = G y := by
    obtain ⟨U, hxUbase, s, hLsection⟩ :=
      TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto L.continuous.continuousAt
    have hxU : x ∈ U := by
      rw [← hbase x]
      exact hxUbase
    obtain ⟨V, hxV, iV, hV⟩ := s.2 ⟨x, hxU⟩
    obtain ⟨G, hGsmooth, hGd, hGval⟩ := hV
    obtain ⟨A, hAsection, hAopen, hxA⟩ := mem_nhds_iff.mp hLsection
    let W : Set M := V ∩ A
    refine ⟨W, G, V.isOpen.inter hAopen, ⟨hxV, hxA⟩,
      hGsmooth.mono inter_subset_left, (fun y hy => hGd y hy.1), ?_⟩
    intro y hy
    obtain ⟨hyUbase, hygerm⟩ := hAsection hy.2
    have hyU : y ∈ U := by
      rw [← hbase y]
      exact hyUbase
    have hsectionValue : s.1 ⟨y, hyU⟩ = ULift.up (G y) := by
      have h := hGval ⟨y, hy.1⟩
      convert h using 1
    dsimp only [f]
    have hvalue := TopCat.stalkToFiber_germ P U (L y).base hyUbase s
    rw [← hygerm] at hvalue
    have hpoint : (⟨(L y).base, hyUbase⟩ : U) = ⟨y, hyU⟩ := Subtype.ext (hbase y)
    rw [hpoint, hsectionValue] at hvalue
    exact congrArg ULift.down hvalue
  have hfsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    apply contMDiff_of_locally_contMDiffOn
    intro x
    obtain ⟨V, G, hVopen, hxV, hGsmooth, hGd, hfeq⟩ := hlocal x
    refine ⟨V, hVopen, hxV, ?_⟩
    exact hGsmooth.congr fun y hy => hfeq y hy
  refine ⟨f, hfsmooth, ?_⟩
  intro x v
  obtain ⟨V, G, hVopen, hxV, hGsmooth, hGd, hfeq⟩ := hlocal x
  have hevent : f =ᶠ[𝓝 x] G := by
    filter_upwards [hVopen.mem_nhds hxV] with y hy
    exact hfeq y hy
  have hmv : mvfderiv (I := I) f x = mvfderiv (I := I) G x := by
    change
      (NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap ∘L
          mfderiv I 𝓘(ℝ, ℝ) f x =
        (NormedSpace.fromTangentSpace (G x)).toContinuousLinearMap ∘L
          mfderiv I 𝓘(ℝ, ℝ) G x
    rw [hevent.self_of_nhds,
      Filter.EventuallyEq.mfderiv_eq
        (I := I) (I' := 𝓘(ℝ, ℝ)) hevent]
    rfl
  rw [hmv]
  exact hGd x hxV v

end DifferentialGeometry.DifferentialForm

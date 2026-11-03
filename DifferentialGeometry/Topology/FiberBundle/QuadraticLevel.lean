module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.VectorBundle.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

open Bundle

private theorem exists_isCompact_superset_quadratic_level_local
    {ZModel M : Type*}
    [NormedAddCommGroup ZModel] [NormedSpace Real ZModel]
    [FiniteDimensional Real ZModel] [Nontrivial ZModel]
    {Z : M -> Type*} [TopologicalSpace M] [forall x, AddCommGroup (Z x)]
    [forall x, Module Real (Z x)]
    [forall x, TopologicalSpace (Z x)]
    [TopologicalSpace (Bundle.TotalSpace ZModel Z)]
    [FiberBundle ZModel Z]
    [T2Space M]
    (q : Bundle.TotalSpace ZModel Z -> Real)
    (hqcont : Continuous q)
    (hqpos : forall p : Bundle.TotalSpace ZModel Z, p.2 ≠ 0 -> 0 < q p)
    (hqsmul : forall (x : M) (c : Real) (z : Z x),
      q (Bundle.TotalSpace.mk' ZModel x (c • z)) =
        c ^ 2 * q (Bundle.TotalSpace.mk' ZModel x z))
    {C : Set M} (hC : IsCompact C)
    (e : Bundle.Trivialization ZModel
      (Bundle.TotalSpace.proj (F := ZModel) (E := Z)))
    [e.IsLinear Real]
    (hCe : C ⊆ e.baseSet) :
    exists L : Set (Bundle.TotalSpace ZModel Z),
      IsCompact L ∧ {p | p.proj ∈ C ∧ q p = 1} ⊆ L := by
  rcases C.eq_empty_or_nonempty with hCempty | hCne
  · subst C
    refine ⟨∅, isCompact_empty, ?_⟩
    simp
  let mkSymm : M × ZModel -> Bundle.TotalSpace ZModel Z := fun z =>
    Bundle.TotalSpace.mk' ZModel z.1 (e.symmL Real z.1 z.2)
  let qCoord : M × ZModel -> Real := fun z => q (mkSymm z)
  have hmkSymm : ContinuousOn mkSymm (e.baseSet ×ˢ Set.univ) := by
    refine e.continuousOn_symm.congr ?_
    intro z hz
    change (Bundle.TotalSpace.mk' ZModel z.1 (e.symmL Real z.1 z.2) :
        Bundle.TotalSpace ZModel Z) =
      Bundle.TotalSpace.mk' ZModel z.1 (e.symm z.1 z.2)
    refine Bundle.TotalSpace.ext rfl ?_
    exact heq_of_eq (e.symmL_apply hz.1 z.2)
  have hqCoord : ContinuousOn qCoord (e.baseSet ×ˢ Set.univ) :=
    hqcont.comp_continuousOn hmkSymm
  let sphere : Set ZModel := Metric.sphere (0 : ZModel) 1
  let unitDomain : Set (M × ZModel) := C ×ˢ sphere
  have hSphereCompact : IsCompact sphere := isCompact_sphere 0 1
  have hSphereNonempty : sphere.Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hUnitCompact : IsCompact unitDomain := hC.prod hSphereCompact
  have hUnitNonempty : unitDomain.Nonempty := hCne.prod hSphereNonempty
  have hUnitSub : unitDomain ⊆ e.baseSet ×ˢ Set.univ :=
    Set.prod_mono hCe (Set.subset_univ sphere)
  obtain ⟨z0, hz0, hz0min⟩ :=
    hUnitCompact.exists_isMinOn hUnitNonempty (hqCoord.mono hUnitSub)
  let m : Real := qCoord z0
  have hz0norm : ‖z0.2‖ = 1 := by
    simpa [unitDomain, sphere, Metric.mem_sphere] using hz0.2
  have hz0ne : z0.2 ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hz0norm
    norm_num at hz0norm
  have hsymmNe : e.symmL Real z0.1 z0.2 ≠ 0 := by
    intro hzero
    apply hz0ne
    calc
      z0.2 = e.continuousLinearMapAt Real z0.1
          (e.symmL Real z0.1 z0.2) :=
        (e.continuousLinearMapAt_symmL (hCe hz0.1) z0.2).symm
      _ = 0 := by rw [hzero, map_zero]
  have hm : 0 < m := by
    change 0 < qCoord z0
    exact hqpos (mkSymm z0) hsymmNe
  let R : Real := max 1 m⁻¹
  have hbound : forall y v, y ∈ C -> qCoord (y, v) = 1 -> ‖v‖ <= R := by
    intro y v hy hlevel
    have hv : v ≠ 0 := by
      intro hv
      subst v
      have hqzero : qCoord (y, 0) = 0 := by
        change q (Bundle.TotalSpace.mk' ZModel y
          (e.symmL Real y (0 : ZModel))) = 0
        rw [map_zero]
        have h := hqsmul y 0 (0 : Z y)
        simpa using h
      rw [hqzero] at hlevel
      norm_num at hlevel
    have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : ZModel := ‖v‖⁻¹ • v
    have hunorm : ‖u‖ = 1 := by
      simp [u, norm_smul, hvnorm]
    have huSphere : u ∈ sphere := by
      simpa [sphere, Metric.mem_sphere] using hunorm
    have hyu : (y, u) ∈ unitDomain := ⟨hy, huSphere⟩
    have hscale : qCoord (y, u) = ‖v‖⁻¹ ^ 2 * qCoord (y, v) := by
      change q (Bundle.TotalSpace.mk' ZModel y (e.symmL Real y u)) = _
      rw [show e.symmL Real y u = ‖v‖⁻¹ • e.symmL Real y v by
        simp [u], hqsmul]
    have hmin : m <= ‖v‖⁻¹ ^ 2 := by
      have h := hz0min hyu
      change m <= qCoord (y, u) at h
      rw [hscale, hlevel, mul_one] at h
      exact h
    have hmul : ‖v‖ ^ 2 * m <= ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
    have hcancel : ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 = 1 := by
      field_simp
    have hnormSqMul : ‖v‖ ^ 2 * m <= 1 := hmul.trans_eq hcancel
    have hnormSq : ‖v‖ ^ 2 <= m⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hnormSqMul)
    by_cases hvone : ‖v‖ <= 1
    · exact hvone.trans (le_max_left 1 m⁻¹)
    · calc
        ‖v‖ <= ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
        _ <= m⁻¹ := hnormSq
        _ <= R := le_max_right 1 m⁻¹
  let ambient : Set (M × ZModel) := C ×ˢ Metric.closedBall 0 R
  have hAmbientCompact : IsCompact ambient :=
    hC.prod (isCompact_closedBall 0 R)
  have hAmbientSub : ambient ⊆ e.baseSet ×ˢ Set.univ :=
    Set.prod_mono hCe (Set.subset_univ _)
  let T : Set (M × ZModel) := {z ∈ ambient | qCoord z = 1}
  have hTClosed : IsClosed T :=
    hAmbientCompact.isClosed.isClosed_eq
      (hqCoord.mono hAmbientSub) continuousOn_const
  have hTCompact : IsCompact T :=
    hAmbientCompact.of_isClosed_subset hTClosed fun _ hz => hz.1
  let L : Set (Bundle.TotalSpace ZModel Z) := mkSymm '' T
  have hTSub : T ⊆ e.baseSet ×ˢ Set.univ := fun _ hz =>
    hAmbientSub hz.1
  have hLCompact : IsCompact L :=
    hTCompact.image_of_continuousOn (hmkSymm.mono hTSub)
  refine ⟨L, hLCompact, ?_⟩
  intro p hp
  have hpbase : p.proj ∈ e.baseSet := hCe hp.1
  let z : M × ZModel := (p.proj, (e p).2)
  have hmkz : mkSymm z = p := by
    change (Bundle.TotalSpace.mk' ZModel p.proj
        (e.symmL Real p.proj (e p).2) : Bundle.TotalSpace ZModel Z) = p
    refine Bundle.TotalSpace.ext rfl ?_
    exact heq_of_eq (by
      rw [e.symmL_apply hpbase, e.symm_proj_apply p hpbase])
  have hqz : qCoord z = 1 := by
    change q (mkSymm z) = 1
    rw [hmkz]
    exact hp.2
  have hzT : z ∈ T := by
    refine ⟨⟨hp.1, ?_⟩, hqz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound p.proj (e p).2 hp.1 hqz
  exact ⟨z, hzT, hmkz⟩

theorem quadratic_level_isCompact
    {ZModel M : Type*}
    [NormedAddCommGroup ZModel] [NormedSpace Real ZModel]
    [FiniteDimensional Real ZModel] [Nontrivial ZModel]
    {Z : M -> Type*} [TopologicalSpace M] [forall x, AddCommGroup (Z x)]
    [forall x, Module Real (Z x)] [forall x, TopologicalSpace (Z x)]
    [TopologicalSpace (Bundle.TotalSpace ZModel Z)] [FiberBundle ZModel Z]
    [VectorBundle Real ZModel Z] [T2Space M] [LocallyCompactSpace M]
    (q : Bundle.TotalSpace ZModel Z -> Real) (hqcont : Continuous q)
    (hqpos : forall p, p.2 ≠ 0 -> 0 < q p)
    (hqsmul : forall x c z, q (Bundle.TotalSpace.mk' ZModel x (c • z)) =
      c ^ 2 * q (Bundle.TotalSpace.mk' ZModel x z))
    {K : Set M} (hK : IsCompact K) :
    IsCompact {p | p.proj ∈ K ∧ q p = 1} := by
  let e (x : M) := trivializationAt ZModel Z x
  have hxbase : forall x : M, x ∈ (e x).baseSet := fun x =>
    FiberBundle.mem_baseSet_trivializationAt' x
  choose C hCcompact hxC hCe using fun x : M =>
    exists_compact_subset (e x).open_baseSet (hxbase x)
  have hlocal : forall x : M, exists L : Set (Bundle.TotalSpace ZModel Z),
      IsCompact L ∧ {p | p.proj ∈ C x ∧ q p = 1} ⊆ L := by
    intro x
    exact exists_isCompact_superset_quadratic_level_local
      q hqcont hqpos hqsmul (hCcompact x) (e x) (hCe x)
  choose L hLcompact hLsup using hlocal
  obtain ⟨t, _, hKt⟩ := hK.elim_nhds_subcover
    (fun x => interior (C x)) (fun x _ => isOpen_interior.mem_nhds (hxC x))
  let Lall : Set (Bundle.TotalSpace ZModel Z) := ⋃ x ∈ t, L x
  have hLallCompact : IsCompact Lall :=
    t.isCompact_biUnion fun x _ => hLcompact x
  have hsub : {p : Bundle.TotalSpace ZModel Z | p.proj ∈ K ∧ q p = 1} ⊆ Lall := by
    intro p hp
    obtain ⟨x, hxt, hpx⟩ := Set.mem_iUnion₂.mp (hKt hp.1)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt,
      hLsup x ⟨interior_subset hpx, hp.2⟩⟩
  have hbaseClosed : IsClosed {p : Bundle.TotalSpace ZModel Z | p.proj ∈ K} :=
    hK.isClosed.preimage (FiberBundle.continuous_proj ZModel Z)
  have hlevelClosed : IsClosed {p : Bundle.TotalSpace ZModel Z | q p = 1} :=
    isClosed_eq hqcont continuous_const
  exact hLallCompact.of_isClosed_subset (hbaseClosed.inter hlevelClosed) hsub

end DifferentialGeometry.Topology

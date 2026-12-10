module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalTubeApplications
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalTube
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SliceOfOrderManifold
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulBaseUnitNormal
public import DifferentialGeometry.Geometry.Metric.InnerProductPositivity
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Hypersurface.OneSided
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Torsion.Free
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Defs

abbrev unitNormalCover {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (S : Set M) : Type _ :=
  {v : TangentBundle I M // v ∈ normalSetFinite g S ∧ g.inner v.proj v.snd v.snd = 1}

def unitNormalCoverProj {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (S : Set M) :
    unitNormalCover g S → S :=
  fun v => ⟨v.1.proj, v.2.1.1⟩

def unitNormalCoverNeg {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (S : Set M) :
    unitNormalCover g S → unitNormalCover g S :=
  fun v => ⟨⟨v.1.proj, (-1 : ℝ) • v.1.snd⟩, smul_mem_normalSetFinite g v.2.1 (-1), by
    change g.inner v.1.proj ((-1 : ℝ) • v.1.snd) ((-1 : ℝ) • v.1.snd) = 1
    rw [map_smul, map_smul, smul_apply, smul_smul]
    norm_num
    exact v.2.2⟩

def unitNormalTube {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (S : Set M) :
    unitNormalCover g S × ℝ → M :=
  fun q => g.expMap (⟨q.1.1.proj, q.2 • q.1.1.snd⟩ : TangentBundle I M)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem unitNormalCoverNeg_neg {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (S : Set M)
    (v : unitNormalCover g S) : unitNormalCoverNeg g S (unitNormalCoverNeg g S v) = v := by
  apply Subtype.ext
  change (⟨v.1.proj, (-1 : ℝ) • (-1 : ℝ) • v.1.snd⟩ : TangentBundle I M) = v.1
  rw [smul_smul]
  norm_num

omit [I.Boundaryless] in
theorem unitNormalTube_neg {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (S : Set M)
    (v : unitNormalCover g S) (t : ℝ) :
    unitNormalTube g S (unitNormalCoverNeg g S v, -t) = unitNormalTube g S (v, t) := by
  change g.expMap (⟨v.1.proj, (-t) • (-1 : ℝ) • v.1.snd⟩ : TangentBundle I M) =
    g.expMap (⟨v.1.proj, t • v.1.snd⟩ : TangentBundle I M)
  rw [smul_smul]
  norm_num

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem continuous_unitNormalCoverProj {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (S : Set M) :
    Continuous (unitNormalCoverProj g S) :=
  ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
    continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem continuous_unitNormalCoverNeg {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (S : Set M) :
    Continuous (unitNormalCoverNeg g S) := by
  have h : ContMDiff I.tangent I.tangent ∞
      (fun v : TangentBundle I M => (⟨v.proj, (-1 : ℝ) • v.snd⟩ : TangentBundle I M)) :=
    fun v => contMDiffAt_smul_tube contMDiffAt_id contMDiffAt_const
  exact (h.continuous.comp continuous_subtype_val).subtype_mk _

end Defs

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [I.Boundaryless] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
theorem unitNormalCoverProj_surjective_and_fibres
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r) {S : Set M} {d : ℕ} (hcodim : Module.finrank ℝ E = d + 1)
    (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d S) :
    Surjective (unitNormalCoverProj g S) ∧
      ∀ v w, unitNormalCoverProj g S v = unitNormalCoverProj g S w ↔
        w = v ∨ w = unitNormalCoverNeg g S v := by
  refine ⟨fun s => ?_, fun v w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨O, -, hsO, ν, -, hunit, hnormal, -⟩ := exists_local_unitNormal_field g hr hcodim hS s.2
    exact ⟨⟨⟨s, ν s⟩, hnormal s ⟨hsO, s.2⟩, hunit s hsO⟩, rfl⟩
  · have hproj : v.1.proj = w.1.proj := congrArg Subtype.val h
    rcases unit_normal_eq_or_neg g hr hcodim hS v.2.1 w.2.1 hproj v.2.2 w.2.2 with h1 | h1
    · left
      exact Subtype.ext (tangentBundle_mk_eq hproj.symm h1)
    · right
      apply Subtype.ext
      change w.1 = (⟨v.1.proj, (-1 : ℝ) • v.1.snd⟩ : TangentBundle I M)
      exact tangentBundle_mk_eq hproj.symm (by rw [h1, neg_one_smul])
  · rcases h with rfl | rfl
    · rfl
    · rfl

theorem isCompact_unitNormalSet [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty) {d : ℕ}
    (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d S) :
    IsCompact {v : TangentBundle I M | v ∈ normalSetFinite g S ∧ g.inner v.proj v.snd v.snd = 1} := by
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  obtain ⟨ε, hε, ψ, hψs, hψ, hψexp, -, -⟩ := exists_normalTube_finite g hr hnorm hSc hSne hS
  set ε₀ : ℝ := ε / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hε₀ε : ε₀ < ε := by rw [hε₀]; linarith
  set L : Set M := {x | infDist x S = ε₀} with hL
  have hLc : IsCompact L := by
    refine (hSc.cthickening (r := ε₀)).of_isClosed_subset
      (isClosed_eq (continuous_infDist_pt S) continuous_const) fun x hx => ?_
    obtain ⟨s, hs, hds⟩ := hSc.exists_infDist_eq_dist hSne x
    exact mem_cthickening_of_dist_le x s ε₀ S hs (by rw [← hds]; exact le_of_eq hx)
  set F : M → TangentBundle I M := fun x => ⟨(ψ x).proj, ε₀⁻¹ • (ψ x).snd⟩ with hF
  have hFc : ContinuousOn F L := by
    intro x hx
    have hxt : infDist x S < ε := by rw [show infDist x S = ε₀ from hx]; exact hε₀ε
    have hψx : ContMDiffAt I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ x :=
      hψs.contMDiffAt ((isOpen_lt (continuous_infDist_pt S) continuous_const).mem_nhds hxt)
    exact (contMDiffAt_smul_tube hψx contMDiffAt_const).continuousAt.continuousWithinAt
  have himage : F '' L =
      {v : TangentBundle I M | v ∈ normalSetFinite g S ∧ g.inner v.proj v.snd v.snd = 1} := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxt : infDist x S < ε := by rw [show infDist x S = ε₀ from hx]; exact hε₀ε
      obtain ⟨hn, -, hlen⟩ := hψ x hxt
      refine ⟨smul_mem_normalSetFinite g hn ε₀⁻¹, ?_⟩
      change g.inner (ψ x).proj (ε₀⁻¹ • (ψ x).snd) (ε₀⁻¹ • (ψ x).snd) = 1
      rw [DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.finite_inner_smul_self]
      have h0 := DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg g (ψ x).proj
        (ψ x).snd
      have hsq : g.inner (ψ x).proj (ψ x).snd (ψ x).snd = ε₀ ^ 2 := by
        rw [← Real.sq_sqrt h0, hlen, show infDist x S = ε₀ from hx]
      rw [hsq]
      field_simp
    · rintro ⟨hvn, hv1⟩
      set a : TangentBundle I M := ⟨v.proj, ε₀ • v.snd⟩ with ha
      have han : a ∈ normalSetFinite g S := smul_mem_normalSetFinite g hvn ε₀
      have halen : Real.sqrt (g.inner a.proj a.snd a.snd) = ε₀ := by
        change Real.sqrt (g.inner v.proj (ε₀ • v.snd) (ε₀ • v.snd)) = ε₀
        rw [DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.finite_inner_smul_self, hv1, mul_one,
          Real.sqrt_sq hε₀pos.le]
      obtain ⟨hψa, hda⟩ := hψexp a han (by rw [halen]; exact hε₀ε)
      refine ⟨g.expMap a, ?_, ?_⟩
      · change infDist (g.expMap a) S = ε₀
        rw [hda, halen]
      · change (⟨(ψ (g.expMap a)).proj, ε₀⁻¹ • (ψ (g.expMap a)).snd⟩ : TangentBundle I M) = v
        rw [hψa]
        change (⟨v.proj, ε₀⁻¹ • ε₀ • v.snd⟩ : TangentBundle I M) = v
        rw [smul_smul, inv_mul_cancel₀ hε₀pos.ne', one_smul]
  rw [← himage]
  exact hLc.image_of_continuousOn hFc

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {X : Type*} [TopologicalSpace X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]

def sheetPartialHomeomorph (p : X → Y) (hp : Continuous p) (V : Set Y) (hV : IsOpen V)
    (sec : Y → X) (hsec : ContinuousOn sec V) (hpsec : ∀ y ∈ V, p (sec y) = y)
    (hopen : IsOpen {z | p z ∈ V ∧ sec (p z) = z}) : OpenPartialHomeomorph X Y where
  toFun := p
  invFun := sec
  source := {z | p z ∈ V ∧ sec (p z) = z}
  target := V
  map_source' := fun _ hz => hz.1
  map_target' := fun y hy => ⟨by rw [hpsec y hy]; exact hy, by rw [hpsec y hy]⟩
  left_inv' := fun _ hz => hz.2
  right_inv' := fun y hy => hpsec y hy
  open_source := hopen
  open_target := hV
  continuousOn_toFun := hp.continuousOn
  continuousOn_invFun := hsec

variable (HY) in
@[instance_reducible]
def sheetChartedSpace (p : X → Y) (hp : Continuous p) (V : X → Set Y) (hV : ∀ w, IsOpen (V w))
    (hpV : ∀ w, p w ∈ V w) (sec : X → Y → X) (hsec : ∀ w, ContinuousOn (sec w) (V w))
    (hpsec : ∀ w, ∀ y ∈ V w, p (sec w y) = y) (hself : ∀ w, sec w (p w) = w)
    (hopen : ∀ w, IsOpen {z | p z ∈ V w ∧ sec w (p z) = z}) : ChartedSpace HY X where
  atlas := range fun w =>
    (sheetPartialHomeomorph p hp (V w) (hV w) (sec w) (hsec w) (hpsec w) (hopen w)).trans
      (chartAt HY (p w))
  chartAt w :=
    (sheetPartialHomeomorph p hp (V w) (hV w) (sec w) (hsec w) (hpsec w) (hopen w)).trans
      (chartAt HY (p w))
  mem_chart_source w := ⟨⟨hpV w, hself w⟩, mem_chart_source HY (p w)⟩
  chart_mem_atlas w := ⟨w, rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem contMDiffAt_sheet_of_comp_sec (p : X → Y) (hp : Continuous p) (V : X → Set Y)
    (hV : ∀ w, IsOpen (V w)) (hpV : ∀ w, p w ∈ V w) (sec : X → Y → X)
    (hsec : ∀ w, ContinuousOn (sec w) (V w)) (hpsec : ∀ w, ∀ y ∈ V w, p (sec w y) = y)
    (hself : ∀ w, sec w (p w) = w) (hopen : ∀ w, IsOpen {z | p z ∈ V w ∧ sec w (p z) = z})
    {m : WithTop ℕ∞} {f : X → N} {w : X} (hf : ContMDiffAt IY J m (fun y => f (sec w y)) (p w)) :
    let _ := sheetChartedSpace HY p hp V hV hpV sec hsec hpsec hself hopen
    ContMDiffAt IY J m f w := by
  let _ := sheetChartedSpace HY p hp V hV hpV sec hsec hpsec hself hopen
  have hcont : ContinuousAt f w := by
    have h1 : ContinuousAt (fun z => f (sec w (p z))) w :=
      ContinuousAt.comp (g := fun y => f (sec w y)) (f := p) hf.continuousAt hp.continuousAt
    refine h1.congr ?_
    filter_upwards [(hopen w).mem_nhds (show w ∈ {z | p z ∈ V w ∧ sec w (p z) = z} from
      ⟨hpV w, hself w⟩)] with z hz
    rw [hz.2]
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨hcont, ?_⟩
  have h2 := hf.2
  rw [hself w] at h2
  exact h2

theorem contMDiffAt_sheet_of_comp_proj (p : X → Y) (hp : Continuous p) (V : X → Set Y)
    (hV : ∀ w, IsOpen (V w)) (hpV : ∀ w, p w ∈ V w) (sec : X → Y → X)
    (hsec : ∀ w, ContinuousOn (sec w) (V w)) (hpsec : ∀ w, ∀ y ∈ V w, p (sec w y) = y)
    (hself : ∀ w, sec w (p w) = w) (hopen : ∀ w, IsOpen {z | p z ∈ V w ∧ sec w (p z) = z})
    {m : WithTop ℕ∞} {gz : N → X} {z₀ : N} (hc : ContinuousAt gz z₀)
    (hg : ContMDiffAt J IY m (fun z => p (gz z)) z₀) :
    let _ := sheetChartedSpace HY p hp V hV hpV sec hsec hpsec hself hopen
    ContMDiffAt J IY m gz z₀ := by
  let _ := sheetChartedSpace HY p hp V hV hpV sec hsec hpsec hself hopen
  rw [contMDiffAt_iff] at hg ⊢
  exact ⟨hc, hg.2⟩

theorem isLocalDiffeomorph_sheet_proj (p : X → Y) (hp : Continuous p) (V : X → Set Y)
    (hV : ∀ w, IsOpen (V w)) (hpV : ∀ w, p w ∈ V w) (sec : X → Y → X)
    (hsec : ∀ w, ContinuousOn (sec w) (V w)) (hpsec : ∀ w, ∀ y ∈ V w, p (sec w y) = y)
    (hself : ∀ w, sec w (p w) = w) (hopen : ∀ w, IsOpen {z | p z ∈ V w ∧ sec w (p z) = z})
    (m : WithTop ℕ∞) :
    let _ := sheetChartedSpace HY p hp V hV hpV sec hsec hpsec hself hopen
    IsLocalDiffeomorph IY IY m p := by
  intro _ w
  set e := sheetPartialHomeomorph p hp (V w) (hV w) (sec w) (hsec w) (hpsec w) (hopen w) with he
  have hpsm : ∀ z : X, ContMDiffAt IY IY m p z := by
    intro z
    refine contMDiffAt_sheet_of_comp_sec p hp V hV hpV sec hsec hpsec hself hopen ?_
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(hV z).mem_nhds (hpV z)] with y hy
    exact hpsec z y hy
  have hsecsm : ContMDiffOn IY IY m (sec w) (V w) := by
    intro y hy
    refine (contMDiffAt_sheet_of_comp_proj p hp V hV hpV sec hsec hpsec hself hopen
      ((hsec w).continuousAt ((hV w).mem_nhds hy)) ?_).contMDiffWithinAt
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(hV w).mem_nhds hy] with y' hy'
    exact hpsec w y' hy'
  exact ⟨{ toPartialEquiv := e.toPartialEquiv
           open_source := e.open_source
           open_target := e.open_target
           contMDiffOn_toFun := fun z _ => (hpsm z).contMDiffWithinAt
           contMDiffOn_invFun := hsecsm }, ⟨hpV w, hself w⟩, fun _ _ => rfl⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_unitNormalCover_tube_data [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty) {d : ℕ}
    (hcodim : Module.finrank ℝ E = d + 1) (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d S) :
    ∃ cs : ChartedSpace (Fin d → ℝ) (unitNormalCover g S), ∃ ε > 0,
      (∀ p ∈ (univ : Set (unitNormalCover g S)) ×ˢ Ioo (-ε) ε,
        ∀ q ∈ (univ : Set (unitNormalCover g S)) ×ˢ Ioo (-ε) ε,
          unitNormalTube g S p = unitNormalTube g S q →
            q = p ∨ q = (unitNormalCoverNeg g S p.1, -p.2)) ∧
      let _ := cs
      let _ := embeddedSliceChartedSpaceOfOrder hS
      ∀ n : ℕ, (n : ℕ∞) ≤ r - 1 →
        IsLocalDiffeomorphOn (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℝ)) I n (unitNormalTube g S)
          ((univ : Set (unitNormalCover g S)) ×ˢ Ioo (-ε) ε) ∧
        IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) n (unitNormalCoverProj g S) := by
  classical
  have hr1 : 1 ≤ r := one_le_two.trans hr
  set m : ℕ∞ω := ((r - 1 : ℕ∞) : ℕ∞ω) with hm
  have hmn : m ≤ (r : ℕ∞ω) + 1 := Exponential.coe_sub_one_le_add_one_tube
  have hmr : m ≤ (r : ℕ∞ω) :=
    (le_add_of_nonneg_right zero_le_one).trans (Exponential.coe_sub_one_add_one_le_tube hr1)
  have hdom := g.geodesicFlowDomain_eq_univ hr hnorm
  have hexpdom : g.expDomain = univ := by
    rw [Bundle.ContMDiffRiemannianMetric.expDomain, hdom, preimage_univ]
  have hexp : ContMDiff I.tangent I (r : ℕ∞ω) g.expMap := by
    have h := g.contMDiffOn_expMap hr1
    rwa [hexpdom, contMDiffOn_univ] at h
  obtain ⟨ε, hε, ψ, hψs, hψ, hψexp, -, -⟩ := exists_normalTube_finite g hr hnorm hSc hSne hS
  have htube : IsOpen {x : M | infDist x S < ε} :=
    isOpen_lt (continuous_infDist_pt S) continuous_const
  have hcal : ∀ (v : unitNormalCover g S) (t : ℝ), |t| < ε →
      ψ (unitNormalTube g S (v, t)) = (⟨v.1.proj, t • v.1.snd⟩ : TangentBundle I M) ∧
        infDist (unitNormalTube g S (v, t)) S = |t| := by
    intro v t ht
    have han := smul_mem_normalSetFinite g v.2.1 t
    have hlen : Real.sqrt (g.inner v.1.proj (t • v.1.snd) (t • v.1.snd)) = |t| := by
      rw [DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.finite_inner_smul_self, v.2.2, mul_one,
        Real.sqrt_sq_eq_abs]
    have h := hψexp _ han (by
      change Real.sqrt (g.inner v.1.proj (t • v.1.snd) (t • v.1.snd)) < ε
      rw [hlen]
      exact ht)
    refine ⟨h.1, ?_⟩
    change infDist (g.expMap (⟨v.1.proj, t • v.1.snd⟩ : TangentBundle I M)) S = |t|
    rw [h.2]
    exact hlen
  have hfield := fun w : unitNormalCover g S =>
    exists_local_unitNormal_field_through g hr hcodim hS w.2.1 w.2.2
  choose O hO hwO ν hνs hunit hnormal hline hthrough using hfield
  set p : unitNormalCover g S → S := unitNormalCoverProj g S with hpdef
  have hp : Continuous p := continuous_unitNormalCoverProj g S
  set V : unitNormalCover g S → Set S := fun w => {s : S | (s : M) ∈ O w} with hVdef
  have hV : ∀ w, IsOpen (V w) := fun w => (hO w).preimage continuous_subtype_val
  have hpV : ∀ w, p w ∈ V w := fun w => hwO w
  set sec : unitNormalCover g S → S → unitNormalCover g S := fun w s =>
    if h : (s : M) ∈ O w then ⟨⟨s, ν w s⟩, hnormal w s ⟨h, s.2⟩, hunit w s h⟩ else w with hsecdef
  have hsec_eq : ∀ w (s : S) (h : (s : M) ∈ O w),
      sec w s = ⟨⟨s, ν w s⟩, hnormal w s ⟨h, s.2⟩, hunit w s h⟩ := fun w s h => by
    rw [hsecdef]
    simp only [h, ↓reduceDIte]
  have hpsec : ∀ w, ∀ s ∈ V w, p (sec w s) = s := by
    intro w s hs
    rw [hsec_eq w s hs]
    rfl
  have hself : ∀ w, sec w (p w) = w := by
    intro w
    rw [hsec_eq w (p w) (hwO w)]
    exact Subtype.ext (tangentBundle_mk_eq rfl (hthrough w))
  have hsec : ∀ w, ContinuousOn (sec w) (V w) := by
    intro w
    have h2 : ContinuousOn (fun s : S => ((sec w s : unitNormalCover g S) : TangentBundle I M))
        (V w) := by
      refine (((hνs w).continuousOn).comp continuous_subtype_val.continuousOn
        (fun s hs => hs)).congr ?_
      intro s hs
      change ((sec w s : unitNormalCover g S) : TangentBundle I M) =
        (⟨(s : M), ν w s⟩ : TangentBundle I M)
      rw [hsec_eq w s hs]
    exact (Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff).mpr h2
  have hsheet_iff : ∀ w (z : unitNormalCover g S), (z.1.proj ∈ O w ∧
      0 < g.inner z.1.proj z.1.snd (ν w z.1.proj)) → sec w (p z) = z := by
    rintro w z ⟨hz1, hz2⟩
    rw [hsec_eq w (p z) hz1]
    apply Subtype.ext
    refine tangentBundle_mk_eq rfl ?_
    have hn1 := hnormal w z.1.proj ⟨hz1, z.2.1.1⟩
    rcases unit_normal_eq_or_neg g hr hcodim hS z.2.1 hn1 rfl z.2.2 (hunit w _ hz1) with h1 | h1
    · exact h1
    · exfalso
      have h1'' : (ν w z.1.proj : E) = -z.1.snd := h1
      have h1' : (ν w z.1.proj : E) = (-1 : ℝ) • z.1.snd := by rw [h1'', neg_one_smul]
      have : g.inner z.1.proj z.1.snd (ν w z.1.proj) = -1 := by
        rw [h1', map_smul, z.2.2]
        norm_num
      linarith
  have hsheet_val : ∀ w (z : unitNormalCover g S), z.1.proj ∈ O w → sec w (p z) = z →
      (z.1.snd : E) = ν w z.1.proj := by
    intro w z hz1 hz2
    have h := congrArg (fun y : unitNormalCover g S => (y.1.snd : E)) hz2
    rw [hsec_eq w (p z) hz1] at h
    exact h.symm
  have hopen : ∀ w, IsOpen {z | p z ∈ V w ∧ sec w (p z) = z} := by
    intro w
    set A : Set (TangentBundle I M) := (fun v : TangentBundle I M => v.proj) ⁻¹' O w with hA
    have hAo : IsOpen A := (hO w).preimage (FiberBundle.continuous_proj E (TangentSpace I))
    have hq : ContinuousOn (fun v : TangentBundle I M => g.inner v.proj v.snd (ν w v.proj)) A := by
      intro v hv
      have hfield : ContMDiffAt I.tangent I.tangent m
          (fun v : TangentBundle I M => (⟨v.proj, ν w v.proj⟩ : TangentBundle I M)) v :=
        ((hνs w).contMDiffAt ((hO w).mem_nhds hv)).comp v
          (Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt
      exact (contMDiffAt_inner_field_tube g hmn (b := fun v : TangentBundle I M => v.proj)
        (v := fun v => v.snd) (w := fun v => ν w v.proj) contMDiffAt_id
        hfield).continuousAt.continuousWithinAt
    have hset : {z : unitNormalCover g S | p z ∈ V w ∧ sec w (p z) = z} =
        Subtype.val ⁻¹' (A ∩ (fun v : TangentBundle I M => g.inner v.proj v.snd (ν w v.proj)) ⁻¹'
          Ioi 0) := by
      ext z
      constructor
      · rintro ⟨hz1, hz2⟩
        refine ⟨hz1, ?_⟩
        change 0 < g.inner z.1.proj z.1.snd (ν w z.1.proj)
        have hzs := hsheet_val w z hz1 hz2
        have key : ∀ X : E, X = ν w z.1.proj → g.inner z.1.proj X (ν w z.1.proj) = 1 := by
          rintro X rfl
          exact hunit w _ hz1
        rw [key _ hzs]
        exact one_pos
      · rintro ⟨hz1, hz2⟩
        exact ⟨hz1, hsheet_iff w z ⟨hz1, hz2⟩⟩
    rw [hset]
    exact (hq.isOpen_inter_preimage hAo isOpen_Ioi).preimage continuous_subtype_val
  let _ := embeddedSliceChartedSpaceOfOrder hS
  let cs : ChartedSpace (Fin d → ℝ) (unitNormalCover g S) :=
    sheetChartedSpace (Fin d → ℝ) p hp V hV hpV sec hsec hpsec hself hopen
  refine ⟨cs, ε, hε, ?_, ?_⟩
  · rintro ⟨v, t⟩ ⟨-, ht⟩ ⟨v', t'⟩ ⟨-, ht'⟩ heq
    have hta : |t| < ε := abs_lt.mpr ⟨ht.1, ht.2⟩
    have hta' : |t'| < ε := abs_lt.mpr ⟨ht'.1, ht'.2⟩
    have h1 := (hcal v t hta).1
    have h2 := (hcal v' t' hta').1
    rw [heq, h2] at h1
    have hproj : v'.1.proj = v.1.proj := by
      have := congrArg (fun z : TangentBundle I M => z.proj) h1
      exact this
    have hsnd : t' • (v'.1.snd : E) = t • (v.1.snd : E) := by
      have := congrArg (fun z : TangentBundle I M => (z.snd : E)) h1
      exact this
    have hv0 : (v.1.snd : E) ≠ 0 := by
      intro h0
      have h := v.2.2
      have h00 : g.inner v.1.proj (0 : TangentSpace I v.1.proj) (0 : TangentSpace I v.1.proj) = 0 := by
        rw [map_zero]
      have key : ∀ X : E, X = 0 → g.inner v.1.proj X X = 0 := by
        rintro X rfl
        exact h00
      rw [key _ h0] at h
      exact zero_ne_one h
    rcases unit_normal_eq_or_neg g hr hcodim hS v.2.1 v'.2.1 hproj.symm v.2.2 v'.2.2 with hs | hs
    · left
      have hsnd' : t' • (v.1.snd : E) = t • (v.1.snd : E) :=
        (congrArg (fun u : E => t' • u) hs.symm).trans hsnd
      have htt : t' = t := smul_left_injective ℝ hv0 hsnd'
      have hvv : v' = v := Subtype.ext (tangentBundle_mk_eq hproj hs)
      rw [hvv, htt]
    · right
      have hsnd' : t' • (-(v.1.snd : E)) = t • (v.1.snd : E) :=
        (congrArg (fun u : E => t' • u) hs.symm).trans hsnd
      have h3 : (-t') • (v.1.snd : E) = t • (v.1.snd : E) :=
        ((neg_smul t' (v.1.snd : E)).trans (smul_neg t' (v.1.snd : E)).symm).trans hsnd'
      have htt : t' = -t := by
        have := smul_left_injective ℝ hv0 h3
        linarith
      have hvv : v' = unitNormalCoverNeg g S v := by
        apply Subtype.ext
        change v'.1 = (⟨v.1.proj, (-1 : ℝ) • v.1.snd⟩ : TangentBundle I M)
        exact tangentBundle_mk_eq hproj (by rw [hs, neg_one_smul])
      rw [hvv, htt]
  · intro _ _ n hn
    have hnm : (n : WithTop ℕ∞) ≤ m := by rw [hm]; exact_mod_cast hn
    have hι : ∀ v : unitNormalCover g S, ContMDiffAt 𝓘(ℝ, Fin d → ℝ) I.tangent m
        (fun v : unitNormalCover g S => (v : TangentBundle I M)) v := by
      intro v
      refine contMDiffAt_sheet_of_comp_sec p hp V hV hpV sec hsec hpsec hself hopen ?_
      have hval : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) I (r : ℕ∞ω) (Subtype.val : S → M) (p v) :=
        contMDiff_val_ofOrder hS (p v)
      have hf : ContMDiffAt I I.tangent m (fun x : M => (⟨x, ν v x⟩ : TangentBundle I M))
          ((p v : S) : M) :=
        (hνs v).contMDiffAt ((hO v).mem_nhds (hwO v))
      refine (hf.comp (p v) (hval.of_le hmr)).congr_of_eventuallyEq ?_
      filter_upwards [(hV v).mem_nhds (hpV v)] with s hs
      rw [hsec_eq v s hs]
      rfl
    have hΦ : ∀ q : unitNormalCover g S × ℝ,
        ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℝ)) I m (unitNormalTube g S) q := by
      intro q
      have h1 : ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℝ)) I.tangent m
          (fun q : unitNormalCover g S × ℝ => (q.1 : TangentBundle I M)) q :=
        (hι q.1).comp q contMDiffAt_fst
      have h3 := contMDiffAt_smul_tube h1
        (contMDiffAt_snd (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, ℝ)))
      exact (hexp.of_le hmr).contMDiffAt.comp q h3
    set foot : M → S := fun x =>
      if h : infDist x S < ε then ⟨(ψ x).proj, (hψ x h).1.1⟩ else ⟨_, hSne.some_mem⟩ with hfootdef
    have hfoot_eq : ∀ x (h : infDist x S < ε), foot x = ⟨(ψ x).proj, (hψ x h).1.1⟩ :=
      fun x h => by
        rw [hfootdef]
        simp only [h, ↓reduceDIte]
    have hfootval : ∀ x, infDist x S < ε → ((foot x : S) : M) = (ψ x).proj := by
      intro x h
      rw [hfoot_eq x h]
    have hψproj : ∀ x, infDist x S < ε →
        ContMDiffAt I I m (fun y => (ψ y).proj) x := fun x hx =>
      (Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt.comp x
        (hψs.contMDiffAt (htube.mem_nhds hx))
    have hfoot : ∀ x, infDist x S < ε → ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) n foot x := by
      intro x hx
      refine contMDiffAt_of_contMDiffAt_val_ofOrder hS (hnm.trans hmr) foot ?_
      refine ((hψproj x hx).of_le hnm).congr_of_eventuallyEq ?_
      filter_upwards [htube.mem_nhds hx] with y hy
      exact hfootval y hy
    refine ⟨?_, isLocalDiffeomorph_sheet_proj p hp V hV hpV sec hsec hpsec hself hopen n⟩
    rintro ⟨⟨w, t₀⟩, -, ht₀⟩
    set sh : Set (unitNormalCover g S) := {z | p z ∈ V w ∧ sec w (p z) = z} with hsh
    set tgt : Set M := {x | infDist x S < ε} ∩ (fun x => (ψ x).proj) ⁻¹' O w with htgt
    set inv : M → unitNormalCover g S × ℝ := fun x =>
      (sec w (foot x), g.inner (ψ x).proj (ψ x).snd (ν w (ψ x).proj)) with hinv
    have htgto : IsOpen tgt := by
      have hc : ContinuousOn (fun x => (ψ x).proj) {x : M | infDist x S < ε} :=
        (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp_continuousOn
          hψs.continuousOn
      exact hc.isOpen_inter_preimage htube (hO w)
    have hfootV : ∀ x ∈ tgt, foot x ∈ V w := by
      intro x hx
      change ((foot x : S) : M) ∈ O w
      rw [hfootval x hx.1]
      exact hx.2
    have hsecfoot : ∀ x ∈ tgt, ((sec w (foot x) : unitNormalCover g S) : TangentBundle I M) =
        ⟨(ψ x).proj, ν w (ψ x).proj⟩ := by
      intro x hx
      rw [hsec_eq w (foot x) (hfootV x hx)]
      exact tangentBundle_mk_eq (hfootval x hx.1) (by rw [hfootval x hx.1])
    let e : PartialEquiv (unitNormalCover g S × ℝ) M :=
      { toFun := unitNormalTube g S
        invFun := inv
        source := sh ×ˢ Ioo (-ε) ε
        target := tgt
        map_source' := by
          rintro ⟨v, t⟩ ⟨hv, ht⟩
          have hta : |t| < ε := abs_lt.mpr ⟨ht.1, ht.2⟩
          obtain ⟨h1, h2⟩ := hcal v t hta
          refine ⟨?_, ?_⟩
          · change infDist (unitNormalTube g S (v, t)) S < ε
            rw [h2]
            exact hta
          · change (ψ (unitNormalTube g S (v, t))).proj ∈ O w
            rw [h1]
            exact hv.1
        map_target' := by
          intro x hx
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [hpsec w _ (hfootV x hx)]
            exact hfootV x hx
          · rw [hpsec w _ (hfootV x hx)]
          · have hcs := DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.abs_finite_inner_le g (ψ x).proj
              (ψ x).snd (ν w (ψ x).proj)
            rw [hunit w _ hx.2, Real.sqrt_one, mul_one, (hψ x hx.1).2.2] at hcs
            exact abs_lt.mp (hcs.trans_lt hx.1)
        left_inv' := by
          rintro ⟨v, t⟩ ⟨hv, ht⟩
          have hta : |t| < ε := abs_lt.mpr ⟨ht.1, ht.2⟩
          obtain ⟨h1, h2⟩ := hcal v t hta
          have hxt : infDist (unitNormalTube g S (v, t)) S < ε := by rw [h2]; exact hta
          have hfv : foot (unitNormalTube g S (v, t)) = p v := by
            rw [hfoot_eq _ hxt]
            apply Subtype.ext
            change (ψ (unitNormalTube g S (v, t))).proj = v.1.proj
            rw [h1]
          have hvs := hsheet_val w v hv.1 hv.2
          change (sec w (foot (unitNormalTube g S (v, t))),
            g.inner (ψ (unitNormalTube g S (v, t))).proj (ψ (unitNormalTube g S (v, t))).snd
              (ν w (ψ (unitNormalTube g S (v, t))).proj)) = (v, t)
          rw [hfv, hv.2, h1]
          refine Prod.ext rfl ?_
          change g.inner v.1.proj (t • v.1.snd) (ν w v.1.proj) = t
          have key : ∀ X : TangentSpace I v.1.proj, X = ν w v.1.proj →
              g.inner v.1.proj (t • X) (ν w v.1.proj) = t := by
            rintro X rfl
            rw [map_smul, smul_apply, hunit w v.1.proj hv.1, smul_eq_mul, mul_one]
          exact key _ hvs
        right_inv' := by
          intro x hx
          change g.expMap (⟨((sec w (foot x) : unitNormalCover g S) : TangentBundle I M).proj,
            g.inner (ψ x).proj (ψ x).snd (ν w (ψ x).proj) •
              ((sec w (foot x) : unitNormalCover g S) : TangentBundle I M).snd⟩ :
                TangentBundle I M) = x
          rw [hsecfoot x hx]
          have hl := hline w (ψ x) (hψ x hx.1).1 hx.2
          exact (congrArg g.expMap (tangentBundle_mk_eq rfl hl.symm)).trans (hψ x hx.1).2.1 }
    refine ⟨{ toPartialEquiv := e
              open_source := (hopen w).prod isOpen_Ioo
              open_target := htgto
              contMDiffOn_toFun := fun q _ => ((hΦ q).of_le hnm).contMDiffWithinAt
              contMDiffOn_invFun := ?_ }, ⟨⟨hpV w, hself w⟩, ht₀⟩, fun _ _ => rfl⟩
    intro x hx
    have hxt : infDist x S < ε := hx.1
    have hC1 : ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) n (fun x => sec w (foot x)) x := by
      refine contMDiffAt_sheet_of_comp_proj p hp V hV hpV sec hsec hpsec hself hopen ?_ ?_
      · exact ContinuousAt.comp (g := sec w) (f := foot)
          ((hsec w).continuousAt ((hV w).mem_nhds (hfootV x hx))) (hfoot x hxt).continuousAt
      · refine (hfoot x hxt).congr_of_eventuallyEq ?_
        filter_upwards [htgto.mem_nhds hx] with y hy
        exact hpsec w _ (hfootV y hy)
    have hC2 : ContMDiffAt I 𝓘(ℝ, ℝ) n
        (fun x => g.inner (ψ x).proj (ψ x).snd (ν w (ψ x).proj)) x := by
      have hψx : ContMDiffAt I I.tangent n ψ x := (hψs.contMDiffAt (htube.mem_nhds hxt)).of_le hnm
      have hfw : ContMDiffAt I I.tangent n
          (fun y => (⟨(ψ y).proj, ν w (ψ y).proj⟩ : TangentBundle I M)) x :=
        (((hνs w).contMDiffAt ((hO w).mem_nhds hx.2)).of_le hnm).comp x
          ((hψproj x hxt).of_le hnm)
      exact contMDiffAt_inner_field_tube g (hnm.trans hmn) (b := fun y => (ψ y).proj)
        (v := fun y => (ψ y).snd) (w := fun y => ν w (ψ y).proj) hψx hfw
    exact (hC1.prodMk hC2).contMDiffWithinAt

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Geometry.Comparison.Soul (embeddedSliceChartedSpace)

section Corestrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem contMDiffAt_embeddedSlice_of_val_tube {S : Set M} {d : ℕ}
    (hS : IsEmbeddedSlice I d S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X]
    (f : X → S) {x : X} (hf : ContMDiffAt J I ∞ (fun y => (f y : M)) x) :
    let _ := embeddedSliceChartedSpace hS
    ContMDiffAt J 𝓘(ℝ, Fin d → ℝ) ∞ f x := by
  intro _
  classical
  obtain ⟨W, hW, hpW, ρ, hρ, hρS, hρfix⟩ :=
    DifferentialGeometry.Topology.Manifold.SmoothApproximation.Hypersurface.exists_local_retraction hS (f x).2
  let Wo : TopologicalSpace.Opens M := ⟨W, hW⟩
  have hρ0 : ContMDiff I I ∞ (fun y : Wo => ρ y) :=
    hρ.comp_contMDiff contMDiff_subtype_val (fun y => y.2)
  have hρS' := DifferentialGeometry.Geometry.Comparison.Soul.embeddedSlice_corestrict_contMDiff hS
    (fun y : Wo => ρ y) hρ0 (fun y => hρS y y.2)
  let κ : X → Wo := fun y => if h : (f y : M) ∈ W then ⟨f y, h⟩ else ⟨f x, hpW⟩
  have hnhds : (fun y => (f y : M)) ⁻¹' W ∈ 𝓝 x :=
    hf.continuousAt.preimage_mem_nhds (hW.mem_nhds hpW)
  have hκval : (Subtype.val ∘ κ) =ᶠ[𝓝 x] fun y => (f y : M) := by
    filter_upwards [hnhds] with y hy
    simp only [comp_apply, κ, dite_eq_left (show (f y : M) ∈ W from hy)]
  have hκ : ContMDiffAt J I ∞ κ x :=
    (DifferentialGeometry.Manifold.contMDiffAt_subtypeVal_comp_iff Wo κ x).mp
      (hf.congr_of_eventuallyEq hκval)
  have hcomp := (hρS' (κ x)).comp x hκ
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hnhds] with y hy
  apply Subtype.ext
  simp only [comp_apply, κ, dite_eq_left (show (f y : M) ∈ W from hy)]
  exact (hρfix (f y) hy (f y).2).symm

end Corestrict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem soulBase_surface [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hdim : Module.finrank ℝ E = 3) {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty)
    (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) 2 S) :
    ∃ (Shat : Set M) (hShat : IsEmbeddedSlice I 2 Shat), IsCompact Shat ∧
      let _ := embeddedSliceChartedSpace hShat
      ∃ b : Shat → M, ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ((r - 1 : ℕ∞) : ℕ∞ω) b ∧ Injective b ∧ range b = S ∧
        ∃ R : M → Shat, (∀ s, R (b s) = s) ∧
          ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, Fin 2 → ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) R x := by
  classical
  obtain ⟨ε, hε, ψ, hψs, hψ, -, hψS, -, hfootc, hfoot⟩ :=
    exists_normalTube_finite_foot g hr hnorm hSc hSne hS
  have htube : IsOpen {x : M | infDist x S < ε} :=
    isOpen_lt (continuous_infDist_pt S) continuous_const
  set footS : M → S := fun x =>
    if h : infDist x S < ε then ⟨(ψ x).proj, (hfoot x h).1⟩ else ⟨_, hSne.some_mem⟩ with hfootSdef
  have hfootS_eq : ∀ x (h : infDist x S < ε), footS x = ⟨(ψ x).proj, (hfoot x h).1⟩ :=
    fun x h => by
      rw [hfootSdef]
      simp only [h, ↓reduceDIte]
  have hfootS_self : ∀ s : S, footS s = s := by
    intro s
    have h0 : infDist (s : M) S < ε := by rw [infDist_zero_of_mem s.2]; exact hε
    rw [hfootS_eq _ h0]
    apply Subtype.ext
    change (ψ (s : M)).proj = s
    rw [hψS s s.2]
  have hfootS_val : ∀ x ∈ S, (fun y => ((footS y : S) : M)) =ᶠ[𝓝 x] fun y => (ψ y).proj := by
    intro x hx
    have h0 : infDist x S < ε := by rw [infDist_zero_of_mem hx]; exact hε
    filter_upwards [htube.mem_nhds h0] with y hy
    rw [hfootS_eq y hy]
  have hfootproj : ∀ x ∈ S, ContMDiffAt I I ((r - 1 : ℕ∞) : ℕ∞ω) (fun y => (ψ y).proj) x := by
    intro x hx
    have h0 : infDist x S < ε := by rw [infDist_zero_of_mem hx]; exact hε
    exact hfootc.contMDiffAt (htube.mem_nhds h0)
  induction r using ENat.recTopCoe with
  | top =>
    have hS' : IsEmbeddedSlice I 2 S := hS
    have htop : ((⊤ - 1 : ℕ∞) : ℕ∞ω) = ∞ := by simp
    refine ⟨S, hS', hSc, ?_⟩
    intro _
    refine ⟨Subtype.val, ?_, Subtype.val_injective, Subtype.range_coe, footS, hfootS_self, ?_⟩
    · rw [htop]
      exact DifferentialGeometry.Geometry.Comparison.Soul.embeddedSlice_inclusion_contMDiff hS'
    · intro x hx
      rw [htop]
      refine contMDiffAt_embeddedSlice_of_val_tube hS' footS ?_
      have h := hfootproj x hx
      rw [htop] at h
      exact h.congr_of_eventuallyEq (hfootS_val x hx)
  | coe k =>
    have hk2 : 2 ≤ k := by exact_mod_cast hr
    set n : ℕ := k - 1 with hn
    have hn1 : 1 ≤ n := by omega
    have hnk : ((k : ℕ∞) - 1 : ℕ∞) = (n : ℕ∞) := by
      rw [hn]
      simp
    have hord : (((k : ℕ∞) - 1 : ℕ∞) : ℕ∞ω) = (n : ℕ∞ω) := by
      rw [hnk]
      rfl
    have hnr : (n : ℕ∞ω) ≤ ((k : ℕ∞) : ℕ∞ω) := by
      have : n ≤ k := by omega
      exact_mod_cast this
    obtain ⟨cs, ε', hε', hinj, hdata⟩ :=
      exists_unitNormalCover_tube_data g hr hnorm hSc hSne (d := 2) (by rw [hdim]) hS
    let _ := cs
    let _ := embeddedSliceChartedSpaceOfOrder hS
    obtain ⟨hloc, hπ⟩ := hdata n (le_of_eq hnk.symm)
    obtain ⟨hπs, hπf⟩ :=
      unitNormalCoverProj_surjective_and_fibres g hr (d := 2) (by rw [hdim]) hS
    have : CompactSpace (unitNormalCover g S) :=
      isCompact_iff_compactSpace.mp (isCompact_unitNormalSet g hr hnorm hSc hSne hS)
    obtain ⟨Shat, hShat, hShatc, -, hβ⟩ :=
      DifferentialGeometry.Topology.Manifold.SmoothApproximation.Hypersurface.exists_smooth_hypersurface_one_sided
        (I := I) (IS := 𝓘(ℝ, Fin 2 → ℝ)) (IS' := 𝓘(ℝ, Fin 2 → ℝ)) (d := 2) (by rw [hdim]) hn1
        (Φ := unitNormalTube g S) (σ := unitNormalCoverNeg g S)
        (δ := ε') hε' le_rfl hloc (continuous_unitNormalCoverNeg g S)
        (unitNormalCoverNeg_neg g S) (unitNormalTube_neg g S) hinj hπ hπs hπf
    refine ⟨Shat, hShat, hShatc, ?_⟩
    intro _
    obtain ⟨β, -⟩ := hβ
    have hval : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I (n : ℕ∞ω) (Subtype.val : S → M) :=
      (contMDiff_val_ofOrder hS).of_le hnr
    refine ⟨fun x => (β x : M), ?_, ?_, ?_, fun x => β.symm (footS x), ?_, ?_⟩
    · rw [hord]
      exact hval.comp β.contMDiff
    · exact Subtype.val_injective.comp β.injective
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (β y).2
      · intro hx
        refine ⟨β.symm ⟨x, hx⟩, ?_⟩
        change ((β (β.symm ⟨x, hx⟩) : S) : M) = x
        rw [β.apply_symm_apply]
    · intro s
      change β.symm (footS ((β s : S) : M)) = s
      rw [hfootS_self, β.symm_apply_apply]
    · intro x hx
      rw [hord]
      have hf : ContMDiffAt I 𝓘(ℝ, Fin 2 → ℝ) (n : ℕ∞ω) footS x := by
        refine contMDiffAt_of_contMDiffAt_val_ofOrder hS hnr footS ?_
        have h := hfootproj x hx
        rw [hord] at h
        exact h.congr_of_eventuallyEq (hfootS_val x hx)
      exact β.symm.contMDiff.contMDiffAt.comp x hf

private theorem soulBase_surface_of_isConnected [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hdim : Module.finrank ℝ E = 3) {S : Set M} (hSc : IsCompact S) (hconn : IsConnected S)
    (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) 2 S) :
    ∃ (Shat : Set M) (hShat : IsEmbeddedSlice I 2 Shat), IsCompact Shat ∧
      let _ := embeddedSliceChartedSpace hShat
      ∃ b : Shat → M, ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ((r - 1 : ℕ∞) : ℕ∞ω) b ∧ Injective b ∧ range b = S ∧
        ∃ R : M → Shat, (∀ s, R (b s) = s) ∧
          ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, Fin 2 → ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) R x :=
  soulBase_surface g hr hnorm hdim hSc hconn.nonempty hS

theorem soulBase_surface_carrier [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hdim : Module.finrank ℝ E = 3) {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty)
    (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) 2 S) :
    ∃ (Shat : Set M) (hShat : IsEmbeddedSlice I 2 Shat),
      let _ := embeddedSliceChartedSpace hShat
      CompactSpace Shat ∧ T2Space Shat ∧ IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ Shat ∧
      ∃ b : Shat → M, ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ((r - 1 : ℕ∞) : ℕ∞ω) b ∧ Injective b ∧ range b = S ∧
        ∃ R : M → Shat, (∀ s, R (b s) = s) ∧
          ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, Fin 2 → ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) R x := by
  obtain ⟨Shat, hShat, hc, hrest⟩ := soulBase_surface g hr hnorm hdim hSc hSne hS
  refine ⟨Shat, hShat, ?_⟩
  intro _
  exact ⟨isCompact_iff_compactSpace.mp hc, inferInstance,
    DifferentialGeometry.Geometry.Comparison.Soul.embeddedSlice_isManifold hShat, hrest⟩

theorem unitNormalCover_wsub_inputs [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty) {d : ℕ}
    (hcodim : Module.finrank ℝ E = d + 1) (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d S) :
    CompactSpace (unitNormalCover g S) ∧ T2Space (unitNormalCover g S) ∧
      Continuous (unitNormalCoverNeg g S) ∧
      (∀ v, unitNormalCoverNeg g S (unitNormalCoverNeg g S v) = v) ∧
      (∀ v t, unitNormalTube g S (unitNormalCoverNeg g S v, -t) = unitNormalTube g S (v, t)) ∧
      Surjective (unitNormalCoverProj g S) ∧
      (∀ v w, unitNormalCoverProj g S v = unitNormalCoverProj g S w ↔
        w = v ∨ w = unitNormalCoverNeg g S v) ∧
      ∃ cs : ChartedSpace (Fin d → ℝ) (unitNormalCover g S), ∃ ε > 0,
        (∀ p ∈ (univ : Set (unitNormalCover g S)) ×ˢ Ioo (-ε) ε,
          ∀ q ∈ (univ : Set (unitNormalCover g S)) ×ˢ Ioo (-ε) ε,
            unitNormalTube g S p = unitNormalTube g S q →
              q = p ∨ q = (unitNormalCoverNeg g S p.1, -p.2)) ∧
        let _ := cs
        let _ := embeddedSliceChartedSpaceOfOrder hS
        ∀ n : ℕ, (n : ℕ∞) ≤ r - 1 →
          IsLocalDiffeomorphOn (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℝ)) I n (unitNormalTube g S)
            ((univ : Set (unitNormalCover g S)) ×ˢ Ioo (-ε) ε) ∧
          IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) n (unitNormalCoverProj g S) := by
  obtain ⟨hs, hf⟩ := unitNormalCoverProj_surjective_and_fibres g hr hcodim hS
  exact ⟨isCompact_iff_compactSpace.mp (isCompact_unitNormalSet g hr hnorm hSc hSne hS),
    inferInstance, continuous_unitNormalCoverNeg g S, unitNormalCoverNeg_neg g S,
    unitNormalTube_neg g S, hs, hf, exists_unitNormalCover_tube_data g hr hnorm hSc hSne hcodim hS⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

module

public import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothLimits
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Continuation
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ContinuationFrontier
public import DifferentialGeometry.Geometry.Flow.CurveShortening.SpatialDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.CurveShortening.SpeedBounds
public import DifferentialGeometry.Geometry.Flow.CurveShortening.SpeedContinuity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.TerminalLimit
public import DifferentialGeometry.Topology.Manifold.ContMDiffOnProductIcc
public import DifferentialGeometry.Topology.Manifold.LeftInverse
public import DifferentialGeometry.Topology.Manifold.SpatialJets

public section

section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.Width.SmoothTubularRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end DifferentialGeometry.RicciFlow.Extinction.Width.SmoothTubularRetraction

end

section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [CompactSpace Q] [Nonempty Q]

end DifferentialGeometry.RicciFlow.Extinction.Width

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

open DifferentialGeometry.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

end

end

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless]
    {D : Geometry.Curvature.RealTimeInterval} {a T : ℝ}

namespace CurveMap

theorem isSolutionOn_Icc_of_Ico
    (haT : a < T) (g : ℝ → SmoothRiemannianMetric I M)
    (hG : Geometry.Curvature.MetricFamilySmoothOn (I := I) (M := M) D g)
    (hreg : Icc a T ⊆ D.regular)
    {c c' : CurveMap M}
    (hsol : c.IsSolutionOn (I := I) g (Ico a T))
    (hsm : c'.SmoothOn (I := I) (Icc a T))
    (himm : c'.ImmersedOn (I := I) (Icc a T))
    (heq : ∀ x t, t ∈ Ico a T → c'.lift x t = c.lift x t) :
    c'.IsSolutionOn (I := I) g (Icc a T) := by
  have hJun : UniqueDiffOn ℝ (Icc a T) := uniqueDiffOn_Icc haT
  have hsol' : c'.IsSolutionOn (I := I) g (Ico a T) := isSolutionOn_congr heq hsol
  have hvel := Field.smoothOn_velocity c' hsm hJun
  have hcurv := Field.smoothOn_curvatureVector g hG hreg hJun c' hsm himm
  refine ⟨hsm, himm, ?_⟩
  intro x t ht
  let V : ℝ → TangentBundle I M :=
    fun s => ⟨c'.lift x s, c'.velocity (I := I) (Icc a T) x s⟩
  let W : ℝ → TangentBundle I M := fun s => ⟨c'.lift x s, c'.curvatureVector g x s⟩
  have hvcont : ContinuousOn V (Icc a T) :=
    hvel.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨mem_univ x, hs⟩)
  have hwcont : ContinuousOn W (Icc a T) :=
    hcurv.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨mem_univ x, hs⟩)
  have hprior : EqOn V W (Ico a T) := by
    intro s hs
    have hMD : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (c'.lift x) (Icc a T) s :=
      (c'.time_slice_contMDiffWithinAt (I := I) (Icc a T) hsm x s
        (Ico_subset_Icc_self hs)).mdifferentiableWithinAt (by simp)
    have hmem : Icc a T ∈ 𝓝[Ico a T] s :=
      Filter.mem_of_superset self_mem_nhdsWithin Ico_subset_Icc_self
    have hder := hMD.mfderivWithin_mono_of_mem_nhdsWithin
      (((uniqueDiffOn_Ico a T) s hs).uniqueMDiffWithinAt) hmem
    have hv : c'.velocity (I := I) (Ico a T) x s =
        c'.velocity (I := I) (Icc a T) x s := congrArg (fun L => L 1) hder
    have h := hv.symm.trans (hsol'.equation x s hs)
    exact congrArg (fun v : TangentSpace I (c'.lift x s) =>
      (⟨c'.lift x s, v⟩ : TangentBundle I M)) h
  have hext := hprior.of_subset_closure hvcont hwcont Ico_subset_Icc_self
    (by rw [closure_Ico haT.ne])
  have htotal := hext ht
  exact congrArg (fun z : TangentBundle I M => z.2) htotal

end CurveMap
end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : CurveMap M} {a b : ℝ}

theorem smoothOn_Icc_of_Ico_of_locally_Icc
    (hc : c.SmoothOn (I := I) (Ico a b))
    (hb : ∀ x : ℝ, ∃ s < b, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => c.lift p.1 p.2) (V ×ˢ Icc s b)) :
    c.SmoothOn (I := I) (Icc a b) := by
  have hc' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => c.lift p.1 p.2) (univ ×ˢ Ico a b) := by
    rw [CurveMap.SmoothOn] at hc
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hc
    exact hc
  have h := hc'.prod_Icc_of_prod_Ico_of_locally_Icc (fun x _ => ?_)
  · rw [CurveMap.SmoothOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  · obtain ⟨s, hsb, V, hV, hxV, hcV⟩ := hb x
    refine ⟨s, hsb, V, hV, hxV, ?_⟩
    rw [univ_inter]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcV
    exact hcV

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem contMDiffOn_Icc_prod_of_chart_spatial_jets
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {a s T : ℝ} (has : a ≤ s) (hsT : s < T)
    (hreg : Icc s T ⊆ D.regular) {c d : CurveMap M}
    (hc : c.IsSolutionOn g (Ico a T))
    (heq : ∀ z t, t ∈ Ico a T → d z t = c z t)
    (β : M) {V : Set ℝ} (hV : IsOpen V)
    (hi : ∀ x ∈ V, ∀ t ∈ Icc s T, d.X (I := I) x t ≠ 0)
    (hchart : MapsTo (fun p : ℝ × ℝ => d.lift p.2 p.1)
      (Icc s T ×ˢ V) (extChartAt I β).source)
    (hGs : ∀ t ∈ Icc s T, ContDiffOn ℝ ∞
      (fun x => extChartAt I β (d.lift x t)) V)
    (hjets : ∀ r : ℕ, ContinuousOn
      (fun p : ℝ × ℝ => iteratedFDeriv ℝ r
        (fun x => extChartAt I β (d.lift x p.1)) p.2) (Icc s T ×ˢ V)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => d.lift p.2 p.1) (Icc s T ×ˢ V) := by
  let G : ℝ → ℝ → E := fun t x => extChartAt I β (d.lift x t)
  have hmap : MapsTo (fun p : ℝ × ℝ => (p, Analysis.jet2 (G p.1) p.2))
      (Icc s T ×ˢ V) (curveShorteningChartDomainJet D g β) := by
    intro p hp
    exact d.chartJet_mem_curveShorteningChartDomainJet β (hreg hp.1)
      (hchart hp) (hi p.2 hp.2 p.1 hp.1)
  have hpde : ∀ t ∈ Ioo s T, ∀ x ∈ V,
      HasDerivAt (fun τ => G τ x)
        (curveShorteningChartRhsJet g β ((t, x), Analysis.jet2 (G t) x)) t := by
    intro t ht x hx
    have htold : t ∈ Ico a T := ⟨has.trans ht.1.le, ht.2⟩
    have hloc : Ico a T ∈ 𝓝 t := Ico_mem_nhds (has.trans_lt ht.1) ht.2
    have hslice : (fun y => extChartAt I β (d.lift y t)) =
        (fun y => extChartAt I β (c.lift y t)) := by
      funext y
      rw [show d.lift y t = c.lift y t from heq (y : AddCircle (1 : ℝ)) t htold]
    have hsrc : c.lift x t ∈ (extChartAt I β).source := by
      rw [← show d.lift x t = c.lift x t from heq (x : AddCircle (1 : ℝ)) t htold]
      exact hchart (x := (t, x)) ⟨⟨ht.1.le, ht.2.le⟩, hx⟩
    have h := hc.hasDerivAt_chartRhsJet β x t hloc hsrc
    have hev : (fun τ => G τ x) =ᶠ[𝓝 t]
        (fun τ => extChartAt I β (c.lift x τ)) := by
      filter_upwards [hloc] with τ hτ
      dsimp [G]
      rw [show d.lift x τ = c.lift x τ from heq (x : AddCircle (1 : ℝ)) τ hτ]
    dsimp only [G]
    rw [hslice]
    exact h.congr_of_eventuallyEq hev
  have hboot := Analysis.contDiffOn_and_equation_Icc_of_time_dependent_spatial_jets
    G s T hsT V hV (curveShorteningChartRhsJet g β)
    (curveShorteningChartDomainJet D g β) (isOpen_curveShorteningChartDomainJet hg β)
    (contDiffOn_curveShorteningChartRhsJet hg β) hmap hGs hjets hpde
  have hback := (contMDiffOn_extChartAt_symm (I := I) β).comp hboot.1.contMDiffOn
    (fun p hp => (extChartAt I β).mapsTo (hchart hp))
  exact hback.congr (fun p hp => ((extChartAt I β).left_inv (hchart hp)).symm)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Extinction.Width

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem isSolutionOn_Icc_of_embedded_spatial_jets
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {a s T : ℝ} (has : a ≤ s) (hsT : s < T)
    (hreg : Icc a T ⊆ D.regular) {c d : CurveMap M}
    (hc : c.IsSolutionOn g (Ico a T))
    (heq : ∀ z t, t ∈ Ico a T → d z t = c z t)
    (hiT : ∀ x, d.X (I := I) x T ≠ 0)
    {N : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : SmoothTubularRetraction e)
    (hGs : ∀ t ∈ Icc s T, ContDiffOn ℝ ∞ (fun x => e.map (d.lift x t)) univ)
    (hjets : ∀ r : ℕ, ContinuousOn
      (fun p : ℝ × ℝ => iteratedFDeriv ℝ r (fun x => e.map (d.lift x p.1)) p.2)
      (Icc s T ×ˢ univ)) :
    d.IsSolutionOn g (Icc a T) := by
  have hiclosed : d.ImmersedOn (I := I) (Icc a T) := by
    intro x t ht
    by_cases hlt : t < T
    · have hXt : d.X (I := I) x t = c.X (I := I) x t :=
        X_congr (fun y => heq (y : AddCircle (1 : ℝ)) t ⟨ht.1, hlt⟩) x
      rw [hXt]
      exact hc.immersed x t ⟨ht.1, hlt⟩
    · have htT : t = T := le_antisymm ht.2 (le_of_not_gt hlt)
      rw [htT]
      exact hiT x
  have hval : ContinuousOn (fun p : ℝ × ℝ => e.map (d.lift p.2 p.1))
      (Icc s T ×ˢ univ) := by
    have h := (continuousMultilinearCurryFin0 ℝ ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn
      (hjets 0)
    exact h.congr (fun p _ => rfl)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => d.lift p.2 p.1) (Icc s T ×ˢ univ) := by
    have h := R.smoothOn.continuousOn.comp hval
      (fun p _ => R.range_subset (mem_range_self (d.lift p.2 p.1)))
    exact h.congr (fun p _ => (R.leftInverse (d.lift p.2 p.1)).symm)
  have hsold : d.SmoothOn (I := I) (Ico a T) := by
    apply hc.smooth.congr
    intro p hp
    exact heq (p.1 : AddCircle (1 : ℝ)) p.2 hp.2
  have hsclosed : d.SmoothOn (I := I) (Icc a T) := by
    apply smoothOn_Icc_of_Ico_of_locally_Icc hsold
    intro x
    let β : M := d.lift x T
    obtain ⟨s', hss', hs'T, V, hV, hxV, hchart⟩ :=
      hcont.exists_mapsTo_Icc_prod_nhds hsT
        (show IsOpen (extChartAt I β).source by rw [extChartAt_source]; exact (chartAt H β).open_source)
        (show d.lift x T ∈ (extChartAt I β).source by exact mem_extChartAt_source β)
    have hsub : Icc s' T ⊆ Icc s T := Icc_subset_Icc hss' le_rfl
    have hsG : ∀ t ∈ Icc s' T, ContDiffOn ℝ ∞ (fun y => e.map (d.lift y t)) V :=
      fun t ht => (hGs t (hsub ht)).mono (subset_univ V)
    have hsjet : ∀ r : ℕ, ContinuousOn
        (fun p : ℝ × ℝ => iteratedFDeriv ℝ r (fun y => e.map (d.lift y p.1)) p.2)
        (Icc s' T ×ˢ V) :=
      fun r => (hjets r).mono (Set.prod_mono hsub (subset_univ V))
    obtain ⟨hcs, hcj⟩ := Analysis.contDiffOn_and_continuousOn_spatial_iteratedFDeriv_extChartAt_of_leftInverse
      (G := fun t x => d.lift x t) (f := e.map) (r := R.retract)
      β hV R.isOpen_neighborhood R.smoothOn R.leftInverse
      (fun p _ => R.range_subset (mem_range_self (d.lift p.2 p.1))) hchart hsG hsjet
    have hlocal := contMDiffOn_Icc_prod_of_chart_spatial_jets hg (has.trans hss') hs'T
      (fun t ht => hreg ⟨has.trans (hsub ht).1, ht.2⟩) hc heq
      β hV (fun y _ t ht => hiclosed y t ⟨has.trans (hsub ht).1, ht.2⟩) hchart hcs hcj
    refine ⟨s', hs'T, V, hV, hxV, ?_⟩
    exact hlocal.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn
      (fun p hp => ⟨hp.2, hp.1⟩)
  exact isSolutionOn_Icc_of_Ico (has.trans_lt hsT) g hg hreg hc hsclosed hiclosed
    (fun x t ht => heq (x : AddCircle (1 : ℝ)) t ht)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Extinction.Width

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

end

section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

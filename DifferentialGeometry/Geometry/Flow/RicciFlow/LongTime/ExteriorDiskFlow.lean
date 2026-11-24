module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskArea
public import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmooth

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.MinimalSurface
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

def postStage (O : ObservationTower P g) (t : ℝ) : OrientedThreeStage.{u} :=
  (O.observe (max t 0) (le_max_right t 0)).stage
    (Fin.last (O.observe (max t 0) (le_max_right t 0)).eventCount)

def postMetric (O : ObservationTower P g) (t : ℝ) : (postStage O t).Metric :=
  (O.observe (max t 0) (le_max_right t 0)).stageMetric
    (Fin.last (O.observe (max t 0) (le_max_right t 0)).eventCount) (max t 0)

theorem postStage_regularSlice (O : ObservationTower P g) (s : RegularSlice O) :
    postStage O s.time = s.stage := by
  have htime : max s.time 0 = s.time := max_eq_left s.positive.le
  have hobs : O.observe (max s.time 0) (le_max_right s.time 0) =
      O.observe s.time s.positive.le := by
    have hsub : (⟨max s.time 0, le_max_right s.time 0⟩ : {t : ℝ // 0 ≤ t}) =
        ⟨s.time, s.positive.le⟩ := Subtype.ext htime
    exact congrArg (fun t : {t : ℝ // 0 ≤ t} => O.observe t.val t.property)
      hsub
  exact congrArg (fun H : ObservedHistory => H.stage (Fin.last H.eventCount)) hobs

theorem postMetric_regularSlice (O : ObservationTower P g) (s : RegularSlice O) :
    HEq (postMetric O s.time) s.metric := by
  have htime : max s.time 0 = s.time := max_eq_left s.positive.le
  have hobs : O.observe (max s.time 0) (le_max_right s.time 0) =
      O.observe s.time s.positive.le := by
    have hsub : (⟨max s.time 0, le_max_right s.time 0⟩ : {t : ℝ // 0 ≤ t}) =
        ⟨s.time, s.positive.le⟩ := Subtype.ext htime
    exact congrArg (fun t : {t : ℝ // 0 ≤ t} => O.observe t.val t.property)
      hsub
  have hmetric : ∀ {H H' : ObservedHistory}, H = H' → ∀ t : ℝ,
      HEq (H.stageMetric (Fin.last H.eventCount) t)
        (H'.stageMetric (Fin.last H'.eventCount) t) := by
    intro H H' h t
    cases h
    rfl
  exact (heq_of_eq (congrArg
    (fun t => (O.observe (max s.time 0) (le_max_right s.time 0)).stageMetric
      (Fin.last (O.observe (max s.time 0) (le_max_right s.time 0)).eventCount) t)
    htime)).trans (hmetric hobs s.time)

def exteriorDiskArea (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) : ℝ → ℝ :=
  exteriorDiskAreaOn (fun t => (postStage O t).Carrier) (postMetric O) W T γ

theorem exteriorDiskArea_nonneg (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) :
    0 ≤ exteriorDiskArea O W T γ t :=
  exteriorDiskAreaOn_nonneg (fun t => (postStage O t).Carrier) (postMetric O) W T γ t

theorem exteriorDiskArea_eq (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier)
    (t : ℝ) (ht : T ≤ t) :
    exteriorDiskArea O W T γ t =
      leastExteriorDiskArea (postMetric O t) (W t) (γ t ht) := by
  simp only [exteriorDiskArea, exteriorDiskAreaOn, dite_eq_left ht]

def hasExteriorDiskMinimizersAfter (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) : Prop :=
  ∀ (t : ℝ) (ht : T ≤ t), ∃ u : C(closedDisk, (postStage O t).Carrier),
    isExteriorSpanningDisk (W t) (γ t ht) u ∧
    DifferentialGeometry.Geometry.riemannianDiskArea (postMetric O t) u =
      exteriorDiskArea O W T γ t

section MorreyAreaFlowSource

open DifferentialGeometry.Geometry

def morreyAreaSOn
    (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
    [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)]
    [∀ t, IsManifold (𝓡 3) ∞ (M t)]
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t : ℝ) : ℝ :=
  if ht : T ≤ t then morreyLeastAreaS (g t) (W t) (γ t ht) else 0

theorem morreyAreaSOn_nonneg
    (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
    [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)]
    [∀ t, IsManifold (𝓡 3) ∞ (M t)]
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t : ℝ) :
    0 ≤ morreyAreaSOn M g W T γ t := by
  unfold morreyAreaSOn
  split
  · exact morreyLeastAreaS_nonneg _ _ _
  · exact le_rfl

theorem morreyAreaSOn_eq
    (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
    [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)]
    [∀ t, IsManifold (𝓡 3) ∞ (M t)]
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t : ℝ) (ht : T ≤ t) :
    morreyAreaSOn M g W T γ t = morreyLeastAreaS (g t) (W t) (γ t ht) := by
  simp [morreyAreaSOn, ht]

theorem morreyAreaSOn_le
    (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
    [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)]
    [∀ t, IsManifold (𝓡 3) ∞ (M t)]
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t : ℝ) (ht : T ≤ t)
    {v : C(closedDisk, M t)} (hv : DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v)
    (hw : DiskWeakJordanTrace (γ t ht) v) (hW : Set.range v ⊆ W t) :
    morreyAreaSOn M g W T γ t ≤ riemannianDiskArea (g t) v := by
  rw [morreyAreaSOn_eq M g W T γ t ht]
  exact morreyLeastAreaS_le (g t) hv hw hW


def morreyAreaS (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) : ℝ → ℝ :=
  morreyAreaSOn (fun t => (postStage O t).Carrier) (postMetric O) W T γ

theorem morreyAreaS_nonneg (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) :
    0 ≤ morreyAreaS O W T γ t :=
  morreyAreaSOn_nonneg (fun t => (postStage O t).Carrier) (postMetric O) W T γ t

theorem morreyAreaS_eq (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier)
    (t : ℝ) (ht : T ≤ t) :
    morreyAreaS O W T γ t = morreyLeastAreaS (postMetric O t) (W t) (γ t ht) :=
  morreyAreaSOn_eq (fun t => (postStage O t).Carrier) (postMetric O) W T γ t ht

theorem morreyAreaS_le (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) (ht : T ≤ t)
    {v : C(closedDisk, (postStage O t).Carrier)}
    (hv : DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v)
    (hw : DiskWeakJordanTrace (γ t ht) v) (hW : Set.range v ⊆ W t) :
    morreyAreaS O W T γ t ≤ riemannianDiskArea (postMetric O t) v :=
  morreyAreaSOn_le (fun t => (postStage O t).Carrier) (postMetric O) W T γ t ht hv hw hW

theorem morreyAreaS_eq_area_open (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) (ht : T ≤ t)
    (U : TopologicalSpace.Opens (postStage O t).Carrier)
    (G : SmoothRiemannianMetric (𝓡 3) U) (hWU : W t ⊆ U)
    (hG : ∀ x : U, (x : (postStage O t).Carrier) ∈ W t →
      G.inner x = ((postMetric O t).restrictOpen U).inner x)
    {γU : freeLoop U} (hγγ : ∀ θ, (γU θ : (postStage O t).Carrier) = γ t ht θ)
    (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk, U)} (hq : IsMorreyDisk G γU q)
    (hqW : Set.range ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(U, (postStage O t).Carrier)).comp q) ⊆ W t) :
    morreyAreaS O W T γ t = riemannianDiskArea (postMetric O t)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, (postStage O t).Carrier)).comp q) := by
  rw [morreyAreaS_eq O W T γ t ht]
  exact (morreyLeastAreaS_eq_area_open (postMetric O t) U G hWU hG (by simp) hγγ hγ hq
    hqW).symm

end MorreyAreaFlowSource

end DifferentialGeometry.RicciFlow.LongTime

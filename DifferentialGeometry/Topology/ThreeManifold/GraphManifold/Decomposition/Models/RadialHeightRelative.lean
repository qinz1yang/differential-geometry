module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle
public import Mathlib.Topology.Maps.Basic
public import DifferentialGeometry.Topology.RelativeInterior
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
local instance radialHeightRelativeCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialHeightRelative_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem negativeSeamTime_open : IsOpenMap (fun q : RadialEdgeBundle.radialNegativeSeam => q.val.2) :=
  isOpenMap_snd.comp RadialEdgeBundle.radialNegativeSeam.isOpen.isOpenMap_subtype_val

theorem height_no_interior_le (t : ℝ) (hlo : -1 < t) (hhi : t < 0)
    (p : carrier.Carrier) (hp : height p = t) :
    p ∉ interior {r : carrier.Carrier | height r ≤ t} := by
  intro hint
  obtain ⟨q, hq⟩ := RadialEdgeBundle.exists_negativeSeam_at p (hp.symm ▸ hlo) (hp.symm ▸ hhi)
  have hqt : q.val.2 = t :=
    (RadialEdgeBundle.height_negativeSeam q).symm.trans ((congrArg height hq).trans hp)
  let U : Set RadialEdgeBundle.radialNegativeSeam := RadialEdgeBundle.negativeSeamToCarrier ⁻¹' interior {r : carrier.Carrier | height r ≤ t}
  have hU : IsOpen U := isOpen_interior.preimage RadialEdgeBundle.negativeSeamToCarrier_smooth.continuous
  have hqU : q ∈ U := by
    change RadialEdgeBundle.negativeSeamToCarrier q ∈ interior {r : carrier.Carrier | height r ≤ t}
    rw [hq]
    exact hint
  have hUsub : U ⊆ {r : RadialEdgeBundle.radialNegativeSeam | r.val.2 ≤ t} := by
    intro r hr
    have hm := interior_subset hr
    change height (RadialEdgeBundle.negativeSeamToCarrier r) ≤ t at hm
    rw [RadialEdgeBundle.height_negativeSeam] at hm
    exact hm
  have hqInt : q ∈ interior {r : RadialEdgeBundle.radialNegativeSeam | r.val.2 ≤ t} :=
    interior_maximal hUsub hU hqU
  change q ∈ interior ((fun q : RadialEdgeBundle.radialNegativeSeam => q.val.2) ⁻¹' Iic t) at hqInt
  have hcont : Continuous (fun q : RadialEdgeBundle.radialNegativeSeam => q.val.2) :=
    continuous_snd.comp continuous_subtype_val
  rw [← IsOpenMap.preimage_interior_eq_interior_preimage negativeSeamTime_open hcont (Iic t),
    interior_Iic] at hqInt
  change q.val.2 < t at hqInt
  exact hqt.not_lt hqInt

theorem height_no_interior_ge (t : ℝ) (hlo : -1 < t) (hhi : t < 0)
    (p : carrier.Carrier) (hp : height p = t) :
    p ∉ interior {r : carrier.Carrier | t ≤ height r} := by
  intro hint
  obtain ⟨q, hq⟩ := RadialEdgeBundle.exists_negativeSeam_at p (hp.symm ▸ hlo) (hp.symm ▸ hhi)
  have hqt : q.val.2 = t :=
    (RadialEdgeBundle.height_negativeSeam q).symm.trans ((congrArg height hq).trans hp)
  let U : Set RadialEdgeBundle.radialNegativeSeam := RadialEdgeBundle.negativeSeamToCarrier ⁻¹' interior {r : carrier.Carrier | t ≤ height r}
  have hU : IsOpen U := isOpen_interior.preimage RadialEdgeBundle.negativeSeamToCarrier_smooth.continuous
  have hqU : q ∈ U := by
    change RadialEdgeBundle.negativeSeamToCarrier q ∈ interior {r : carrier.Carrier | t ≤ height r}
    rw [hq]
    exact hint
  have hUsub : U ⊆ {r : RadialEdgeBundle.radialNegativeSeam | t ≤ r.val.2} := by
    intro r hr
    have hm := interior_subset hr
    change t ≤ height (RadialEdgeBundle.negativeSeamToCarrier r) at hm
    rw [RadialEdgeBundle.height_negativeSeam] at hm
    exact hm
  have hqInt : q ∈ interior {r : RadialEdgeBundle.radialNegativeSeam | t ≤ r.val.2} :=
    interior_maximal hUsub hU hqU
  change q ∈ interior ((fun q : RadialEdgeBundle.radialNegativeSeam => q.val.2) ⁻¹' Ici t) at hqInt
  have hcont : Continuous (fun q : RadialEdgeBundle.radialNegativeSeam => q.val.2) :=
    continuous_snd.comp continuous_subtype_val
  rw [← IsOpenMap.preimage_interior_eq_interior_preimage negativeSeamTime_open hcont (Ici t),
    interior_Ici] at hqInt
  change t < q.val.2 at hqInt
  exact hqt.not_gt hqInt

theorem height_interior_le (t : ℝ) (hlo : -1 < t) (hhi : t < 0) :
    interior {p : carrier.Carrier | height p ≤ t} = {p | height p < t} := by
  ext p
  constructor
  · intro hp
    have hm := interior_subset hp
    change height p ≤ t at hm
    change height p < t
    exact lt_of_le_of_ne hm fun heq => height_no_interior_le t hlo hhi p heq hp
  · intro hp
    have hs : {r : carrier.Carrier | height r < t} ⊆ {r | height r ≤ t} :=
      fun r hr => (show height r < t from hr).le
    exact interior_maximal hs (isOpen_lt height_continuous continuous_const) hp

theorem height_interior_ge (t : ℝ) (hlo : -1 < t) (hhi : t < 0) :
    interior {p : carrier.Carrier | t ≤ height p} = {p | t < height p} := by
  ext p
  constructor
  · intro hp
    have hm := interior_subset hp
    change t ≤ height p at hm
    change t < height p
    exact lt_of_le_of_ne hm fun heq => height_no_interior_ge t hlo hhi p heq.symm hp
  · intro hp
    have hs : {r : carrier.Carrier | t < height r} ⊆ {r | t ≤ height r} :=
      fun r hr => (show t < height r from hr).le
    exact interior_maximal hs (isOpen_lt continuous_const height_continuous) hp

theorem height_interior_band (a b : ℝ) (ha : -1 < a) (ha0 : a < 0)
    (hb : -1 < b) (hb0 : b < 0) :
    interior {p : carrier.Carrier | a ≤ height p ∧ height p ≤ b} =
      {p | a < height p ∧ height p < b} := by
  change interior ({p : carrier.Carrier | a ≤ height p} ∩ {p | height p ≤ b}) = _
  rw [interior_inter, height_interior_ge a ha ha0, height_interior_le b hb hb0]
  rfl

def negativeSeamBelow (u : ℝ) : TopologicalSpace.Opens RadialEdgeBundle.radialNegativeSeam :=
  ⟨{q | q.val.2 < u}, isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const⟩

def negativeSeamSublevel (u : ℝ) (q : negativeSeamBelow u) :
    {p : carrier.Carrier | height p ≤ u} :=
  ⟨RadialEdgeBundle.negativeSeamToCarrier q.val, by
    change height (RadialEdgeBundle.negativeSeamToCarrier q.val) ≤ u
    rw [RadialEdgeBundle.height_negativeSeam]
    exact q.property.le⟩

theorem negativeSeamSublevel_continuous (u : ℝ) : Continuous (negativeSeamSublevel u) :=
  (RadialEdgeBundle.negativeSeamToCarrier_smooth.continuous.comp continuous_subtype_val).subtype_mk _

theorem negativeSeamBelowTime_open (u : ℝ) :
    IsOpenMap (fun q : negativeSeamBelow u => q.val.val.2) :=
  negativeSeamTime_open.comp (negativeSeamBelow u).isOpen.isOpenMap_subtype_val

theorem height_sublevel_no_interior_ge (u s : ℝ) (hlo : -1 < s) (hhi : s < 0)
    (hsu : s < u) (p : {p : carrier.Carrier | height p ≤ u}) (hp : height p.val = s) :
    p ∉ interior {r : {p : carrier.Carrier | height p ≤ u} | s ≤ height r.val} := by
  intro hint
  obtain ⟨q, hq⟩ := RadialEdgeBundle.exists_negativeSeam_at p.val (hp.symm ▸ hlo) (hp.symm ▸ hhi)
  have hqt : q.val.2 = s :=
    (RadialEdgeBundle.height_negativeSeam q).symm.trans ((congrArg height hq).trans hp)
  let r : negativeSeamBelow u := ⟨q, by change q.val.2 < u; rw [hqt]; exact hsu⟩
  have hr : negativeSeamSublevel u r = p := Subtype.ext hq
  let U : Set (negativeSeamBelow u) := (negativeSeamSublevel u) ⁻¹'
    interior {r : {p : carrier.Carrier | height p ≤ u} | s ≤ height r.val}
  have hU : IsOpen U := isOpen_interior.preimage (negativeSeamSublevel_continuous u)
  have hrU : r ∈ U := by
    change negativeSeamSublevel u r ∈
      interior {r : {p : carrier.Carrier | height p ≤ u} | s ≤ height r.val}
    rw [hr]
    exact hint
  have hUsub : U ⊆ {r : negativeSeamBelow u | s ≤ r.val.val.2} := by
    intro r hr
    have hm := interior_subset hr
    change s ≤ height (RadialEdgeBundle.negativeSeamToCarrier r.val) at hm
    rw [RadialEdgeBundle.height_negativeSeam] at hm
    exact hm
  have hrInt : r ∈ interior {r : negativeSeamBelow u | s ≤ r.val.val.2} :=
    interior_maximal hUsub hU hrU
  change r ∈ interior ((fun q : negativeSeamBelow u => q.val.val.2) ⁻¹' Ici s) at hrInt
  have hcont : Continuous (fun q : negativeSeamBelow u => q.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  rw [← IsOpenMap.preimage_interior_eq_interior_preimage (negativeSeamBelowTime_open u)
    hcont (Ici s), interior_Ici] at hrInt
  change s < r.val.val.2 at hrInt
  rw [hqt] at hrInt
  exact lt_irrefl s hrInt

theorem height_sublevel_interior_ge (u s : ℝ) (hlo : -1 < s) (hhi : s < 0)
    (hsu : s < u) :
    interior {p : {p : carrier.Carrier | height p ≤ u} | s ≤ height p.val} =
      {p | s < height p.val} := by
  ext p
  constructor
  · intro hp
    have hm := interior_subset hp
    change s ≤ height p.val at hm
    change s < height p.val
    exact lt_of_le_of_ne hm fun h => height_sublevel_no_interior_ge u s hlo hhi hsu p h.symm hp
  · intro hp
    have he : {r : {p : carrier.Carrier | height p ≤ u} | s < height r.val} ⊆
        {r | s ≤ height r.val} := fun r hr => (show s < height r.val from hr).le
    exact interior_maximal he
      (isOpen_lt continuous_const (height_continuous.comp continuous_subtype_val)) hp

theorem height_relInt_band (u s : ℝ) (hlo : -1 < s) (hhi : s < 0) (hsu : s < u) :
    Topology.relInterior {p : carrier.Carrier | height p ≤ u} {p | s ≤ height p ∧ height p ≤ u} =
      {p | s < height p ∧ height p ≤ u} := by
  have hp : (Subtype.val : {p : carrier.Carrier | height p ≤ u} → carrier.Carrier) ⁻¹'
      {p | s ≤ height p ∧ height p ≤ u} =
      {p : {p : carrier.Carrier | height p ≤ u} | s ≤ height p.val} := by
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, p.property⟩⟩
  unfold Topology.relInterior
  rw [hp, height_sublevel_interior_ge u s hlo hhi hsu]
  ext p
  exact ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ ⟨hq, q.property⟩,
    fun ⟨hs, hu⟩ => ⟨⟨p, hu⟩, hs, rfl⟩⟩

theorem height_sublevel_no_interior_le (u s : ℝ) (hlo : -1 < s) (hhi : s < 0)
    (hsu : s < u) (p : {p : carrier.Carrier | height p ≤ u}) (hp : height p.val = s) :
    p ∉ interior {r : {p : carrier.Carrier | height p ≤ u} | height r.val ≤ s} := by
  intro hint
  obtain ⟨q, hq⟩ := RadialEdgeBundle.exists_negativeSeam_at p.val (hp.symm ▸ hlo) (hp.symm ▸ hhi)
  have hqt : q.val.2 = s :=
    (RadialEdgeBundle.height_negativeSeam q).symm.trans ((congrArg height hq).trans hp)
  let r : negativeSeamBelow u := ⟨q, by change q.val.2 < u; rw [hqt]; exact hsu⟩
  have hr : negativeSeamSublevel u r = p := Subtype.ext hq
  let U : Set (negativeSeamBelow u) := (negativeSeamSublevel u) ⁻¹'
    interior {r : {p : carrier.Carrier | height p ≤ u} | height r.val ≤ s}
  have hU : IsOpen U := isOpen_interior.preimage (negativeSeamSublevel_continuous u)
  have hrU : r ∈ U := by
    change negativeSeamSublevel u r ∈
      interior {r : {p : carrier.Carrier | height p ≤ u} | height r.val ≤ s}
    rw [hr]
    exact hint
  have hUsub : U ⊆ {r : negativeSeamBelow u | r.val.val.2 ≤ s} := by
    intro r hr
    have hm := interior_subset hr
    change height (RadialEdgeBundle.negativeSeamToCarrier r.val) ≤ s at hm
    rw [RadialEdgeBundle.height_negativeSeam] at hm
    exact hm
  have hrInt : r ∈ interior {r : negativeSeamBelow u | r.val.val.2 ≤ s} :=
    interior_maximal hUsub hU hrU
  change r ∈ interior ((fun q : negativeSeamBelow u => q.val.val.2) ⁻¹' Iic s) at hrInt
  have hcont : Continuous (fun q : negativeSeamBelow u => q.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  rw [← IsOpenMap.preimage_interior_eq_interior_preimage (negativeSeamBelowTime_open u)
    hcont (Iic s), interior_Iic] at hrInt
  change r.val.val.2 < s at hrInt
  rw [hqt] at hrInt
  exact lt_irrefl s hrInt

theorem height_sublevel_interior_le (u s : ℝ) (hlo : -1 < s) (hhi : s < 0)
    (hsu : s < u) :
    interior {p : {p : carrier.Carrier | height p ≤ u} | height p.val ≤ s} =
      {p | height p.val < s} := by
  ext p
  constructor
  · intro hp
    have hm := interior_subset hp
    change height p.val ≤ s at hm
    change height p.val < s
    exact lt_of_le_of_ne hm fun h => height_sublevel_no_interior_le u s hlo hhi hsu p h hp
  · intro hp
    have he : {r : {p : carrier.Carrier | height p ≤ u} | height r.val < s} ⊆
        {r | height r.val ≤ s} := fun r hr => (show height r.val < s from hr).le
    exact interior_maximal he
      (isOpen_lt (height_continuous.comp continuous_subtype_val) continuous_const) hp

theorem height_relInt_le (u s : ℝ) (hlo : -1 < s) (hhi : s < 0) (hsu : s < u) :
    Topology.relInterior {p : carrier.Carrier | height p ≤ u} {p | height p ≤ s} =
      {p | height p < s ∧ height p ≤ u} := by
  unfold Topology.relInterior
  change Subtype.val '' interior {p : {p : carrier.Carrier | height p ≤ u} |
    height p.val ≤ s} = _
  rw [height_sublevel_interior_le u s hlo hhi hsu]
  ext p
  exact ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ ⟨hq, q.property⟩,
    fun ⟨hs, hu⟩ => ⟨⟨p, hu⟩, hs, rfl⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

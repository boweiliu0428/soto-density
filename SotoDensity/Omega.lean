module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
namespace SotoDensity
open Filter Topology Set

def limitSet {X : Type*} [TopologicalSpace X] (u : ℕ → X) : Set X :=
  {x | MapClusterPt x atTop u}

private theorem lift_cluster {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {u : ℕ → X} {g : X → Y} (hg : Continuous g)
    {y : Y} (hy : MapClusterPt y atTop (g ∘ u)) :
    ∃ x ∈ limitSet u, g x = y := by
  change ClusterPt y (map (g ∘ u) atTop) at hy
  rw [← Filter.map_map] at hy
  obtain ⟨x,hxy,hx⟩ := hg.isProperMap.clusterPt_of_mapClusterPt hy
  exact ⟨x,hx,hxy⟩

theorem observable_limitSet {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (u : ℕ → X) (g : X → Y) (hg : Continuous g) :
    limitSet (g ∘ u) = g '' limitSet u := by
  ext y
  constructor
  · exact lift_cluster hg
  · rintro ⟨x,hx,rfl⟩
    exact MapClusterPt.tendsto_comp hg.continuousAt hx

theorem invariant_limitSet {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (u : ℕ → X) (F : X → X) (hF : Continuous F) (step : ∀ n, F (u n) = u (n+1)) :
    F '' limitSet u = limitSet u := by
  rw [← observable_limitSet u F hF]
  ext x
  change ClusterPt x (map (F ∘ u) atTop) ↔ ClusterPt x (map u atTop)
  have e : F ∘ u = u ∘ (fun n => n+1) := funext step
  rw [e,← Filter.map_map,map_add_atTop_eq_nat]

theorem observable_converges {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (u : ℕ → X) (g : X → Y) (hg : Continuous g)
    {y : Y} (h : ∀ x ∈ limitSet u, g x = y) : Tendsto (g ∘ u) atTop (𝓝 y) := by
  apply (isCompact_range hg).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => ⟨u n,rfl⟩)
  intro z _ hz
  obtain ⟨x,hx,rfl⟩ := lift_cluster hg hz
  exact h x hx

end SotoDensity

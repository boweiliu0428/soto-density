module

public import SotoDensity.Counterexample
public import SotoDensity.Distance
public import SotoDensity.Segment

@[expose] public section
noncomputable section
namespace SotoDensity
open Filter Topology

/-- The fair-input instance of the finite-radius conjecture, with identity
emulation expressed in the original normalized word-count distance. -/
def FairFiniteRadiusConjecture : Prop := ∀ F : Rule,
  Tendsto (fun n => ((differingWords F n).card : ℝ) / 2^(window F n).card)
    atTop (𝓝 0) → HasFiniteModes (density ∘ evolution F)

theorem refutes_fair_finite_radius (hds : SegmentRealization) : ¬ FairFiniteRadiusConjecture := by
  intro proposed
  obtain ⟨F,hD,_,hm⟩ := soto_counterexample hds
  apply hm (proposed F ?_)
  simpa only [Function.comp_def,change_eq_word_fraction] using hD

end SotoDensity

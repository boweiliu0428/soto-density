module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace SotoDensity
open Filter Topology Set MeasureTheory ProbabilityTheory

abbrev Config := ℤ → Bool
abbrev Law := ProbabilityMeasure Config
abbrev Weight := Set.Icc (0:ℝ) 1
def half : Weight := ⟨1/2, by norm_num, by norm_num⟩
def monoConfig (b : Bool) : Config := fun _ => b

/-- A binary local rule with a finite, symmetric read window on the integer line. -/
structure Rule where
  radius : ℕ
  table : (Fin (2*radius+1) → Bool) → Bool

def Rule.run (F : Rule) (x : Config) (i : ℤ) : Bool :=
  F.table (fun k => x (i + (k.val : ℤ) - (F.radius : ℤ)))

theorem Rule.continuous_run (F : Rule) : Continuous F.run := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := F.table)).comp
    (continuous_pi fun k => continuous_apply (i + (k.val:ℤ) - (F.radius:ℤ)))

def Rule.onConstant (F : Rule) (b : Bool) : Bool := F.table (fun _ => b)

@[simp] theorem Rule.run_constant (F : Rule) (b : Bool) :
    F.run (monoConfig b) = monoConfig (F.onConstant b) := rfl

def fair : Law :=
  ⟨Measure.infinitePi (fun _ : ℤ => bernoulliMeasure true false half), inferInstance⟩

def Rule.push (F : Rule) (μ : Law) : Law := μ.map F.run
def evolution (F : Rule) : ℕ → Law
  | 0 => fair
  | n+1 => F.push (evolution F n)

def atoms (a b : Bool) (p : Weight) : Law :=
  ⟨bernoulliMeasure (monoConfig a) (monoConfig b) p, inferInstance⟩

def mixture := atoms true false
def segment : Set Law := {μ | ∃ p : Weight, (p:ℝ) ≤ 1/2 ∧ μ = mixture p}

def oneEvent : Set Config := {x | x 0 = true}
def flipEvent (F : Rule) : Set Config := {x | F.run x 0 ≠ x 0}
def density (μ : Law) : ℝ := μ oneEvent
def change (F : Rule) (μ : Law) : ℝ := μ (flipEvent F)

theorem one_clopen : IsClopen oneEvent :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (0:ℤ))

theorem flip_clopen (F : Rule) : IsClopen (flipEvent F) := by
  let E : Set (Bool × Bool) := {v | v.1 ≠ v.2}
  exact (isClopen_discrete E).preimage
    (((continuous_apply (0:ℤ)).comp F.continuous_run).prodMk (continuous_apply (0:ℤ)))

theorem event_continuous (s : Set Config) (hs : IsClopen s) :
    Continuous (fun μ : Law => (μ s : ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact NNReal.continuous_coe.continuousAt.tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto (μ := μ) tendsto_id hs)

theorem Rule.continuous_push (F : Rule) : Continuous F.push :=
  ProbabilityMeasure.continuous_map F.continuous_run

theorem Rule.push_atoms (F : Rule) (a b : Bool) (p : Weight) :
    F.push (atoms a b p) = atoms (F.onConstant a) (F.onConstant b) p := by
  apply Subtype.ext
  exact map_bernoulliMeasure (monoConfig a) (monoConfig b) F.run p

private theorem prob_atoms (a b : Bool) (p : Weight) (s : Set Config)
    (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    ((atoms a b p) s : ℝ) =
      if monoConfig a ∈ s then (if monoConfig b ∈ s then 1 else (p:ℝ))
      else (if monoConfig b ∈ s then 1-(p:ℝ) else 0) := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact bernoulliMeasure_real_apply p hs

@[simp] theorem density_mixture (p : Weight) : density (mixture p) = (p:ℝ) := by
  classical
  rw [density,mixture,prob_atoms _ _ _ _ one_clopen.1.measurableSet]
  simp [oneEvent,monoConfig]

theorem density_atoms (a b : Bool) (p : Weight) :
    density (atoms a b p) = if a then (if b then 1 else (p:ℝ))
      else (if b then 1-(p:ℝ) else 0) := by
  classical
  rw [density,prob_atoms _ _ _ _ one_clopen.1.measurableSet]
  cases a <;> cases b <;> simp [oneEvent,monoConfig]

theorem change_mixture (F : Rule) (h : ∀ b, F.onConstant b = b) (p : Weight) :
    change F (mixture p) = 0 := by
  classical
  have hm (b : Bool) : monoConfig b ∉ flipEvent F := by
    simp [flipEvent,F.run_constant,h,monoConfig]
  simp [change,mixture,prob_atoms _ _ _ _ (flip_clopen F).1.measurableSet,hm]

/-- The length-two cylinder used in the word-avoidance hypothesis of Corollary 8. -/
theorem word01_zero (p : Weight) :
    ((mixture p) {x | x 0 = false ∧ x 1 = true} : ℝ) = 0 := by
  classical
  have hm : MeasurableSet {x : Config | x 0 = false ∧ x 1 = true} := by
    change MeasurableSet (((fun x : Config => x 0) ⁻¹' {false}) ∩
      ((fun x : Config => x 1) ⁻¹' {true}))
    exact ((measurable_pi_apply 0) (measurableSet_singleton false)).inter
      ((measurable_pi_apply 1) (measurableSet_singleton true))
  rw [mixture,prob_atoms _ _ _ _ hm]
  simp [monoConfig]

end SotoDensity

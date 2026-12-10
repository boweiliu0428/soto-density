module

public import SotoDensity.Binary
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SotoDensity
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Law after n updates as the pushforward by the n-fold iterate. -/
theorem evolved_measure (F : Rule) (n : ℕ) :
    (evolution F n).toMeasure = fair.toMeasure.map (F.run^[n]) := by
  induction n with
  | zero => simp [evolution]
  | succ n ih =>
    change ((evolution F n).toMeasure.map F.run) = _
    rw [ih,Measure.map_map F.continuous_run.measurable (F.continuous_run.iterate n).measurable]
    rw [Function.iterate_succ']

private theorem coin_point (b : Bool) :
    bernoulliMeasure true false half {b} = (2:ℝ≥0∞)⁻¹ := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by norm_num)).mp
  change (bernoulliMeasure true false half).real {b} = _
  cases b <;> norm_num [bernoulliMeasure_real_apply,half,unitInterval.toNNReal,unitInterval.symm]

/-- Counting fair input words on any finite set of sites. -/
theorem fair_cylinder (W : Finset ℤ) (A : Finset (W → Bool)) :
    fair.toMeasure (MeasureTheory.cylinder W (↑A : Set (W → Bool))) =
      A.card * ((2:ℝ≥0∞)⁻¹)^W.card := by
  classical
  rw [show fair.toMeasure = Measure.infinitePi (fun _ : ℤ => bernoulliMeasure true false half)
    from rfl,Measure.infinitePi_cylinder _ A.measurableSet]
  rw [show (↑A : Set (W → Bool)) = ⋃ w ∈ A, ({w} : Set (W → Bool)) by ext; simp]
  rw [measure_biUnion_finset (fun _ _ _ _ h => disjoint_singleton.mpr h)
    (fun w _ => measurableSet_singleton w)]
  simp [Measure.pi_singleton,coin_point]

def Rule.reach (F : Rule) (n : ℕ) : ℤ := (n:ℤ)*F.radius

theorem light_cone (F : Rule) (n : ℕ) (x y : Config) (i : ℤ)
    (h : ∀ j, i-F.reach n ≤ j → j ≤ i+F.reach n → x j = y j) :
    F.run^[n] x i = F.run^[n] y i := by
  induction n generalizing i with
  | zero => exact h i (by simp [Rule.reach]) (by simp [Rule.reach])
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply congrArg F.table
    funext k
    apply ih
    intro j hlo hhi
    have hk : (k.val:ℤ) < 2*(F.radius:ℤ)+1 := by exact_mod_cast k.isLt
    have hk' : (0:ℤ) ≤ k.val := by positivity
    simp only [Rule.reach,Nat.cast_succ,add_mul,one_mul] at h hlo hhi
    exact h j (by omega) (by omega)

def window (F : Rule) (n : ℕ) := Finset.Icc (-F.reach (n+1)) (F.reach (n+1))

def extendWord (W : Finset ℤ) (w : W → Bool) : Config :=
  fun i => if h : i ∈ W then w ⟨i,h⟩ else false

/-- Words on the common read window on which the two iterated central bits differ. -/
def differingWords (F : Rule) (n : ℕ) : Finset (window F n → Bool) :=
  Finset.univ.filter fun w =>
    F.run^[n+1] (extendWord _ w) 0 ≠ F.run^[n] (extendWord _ w) 0

private theorem event_cylinder (F : Rule) (n : ℕ) :
    (F.run^[n]) ⁻¹' flipEvent F =
      MeasureTheory.cylinder (window F n) (↑(differingWords F n)) := by
  ext x
  let W := window F n
  let w : W → Bool := fun i => x i.val
  have agree (j : ℤ) (hj : j ∈ W) : extendWord W w j = x j := by simp [extendWord,hj,w]
  have inc : F.reach n ≤ F.reach (n+1) := by
    simp only [Rule.reach,Nat.cast_add,Nat.cast_one,add_mul,one_mul]; omega
  have replace (k : ℕ) (hk : F.reach k ≤ F.reach (n+1)) :
      F.run^[k] (extendWord W w) 0 = F.run^[k] x 0 := by
    apply light_cone
    intro j hlo hhi
    apply agree
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  change (F.run (F.run^[n] x) 0 ≠ F.run^[n] x 0) ↔ w ∈ differingWords F n
  simp only [differingWords,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [replace (n+1) le_rfl, replace n inc, Function.iterate_succ_apply']

/-- Exact equality of the flip probability and the uniform finite-word rule
distance of Fukś and Gómez Soto, including n=0 and radius-zero rules. -/
theorem change_eq_word_fraction (F : Rule) (n : ℕ) :
    change F (evolution F n) = ((differingWords F n).card : ℝ) / 2^(window F n).card := by
  rw [change,← ProbabilityMeasure.measureReal_eq_coe_coeFn, measureReal_def,
    evolved_measure,Measure.map_apply (F.continuous_run.iterate n).measurable
      (flip_clopen F).1.measurableSet,event_cylinder,fair_cylinder]
  simp [ENNReal.toReal_mul,ENNReal.toReal_pow,div_eq_mul_inv]

end SotoDensity

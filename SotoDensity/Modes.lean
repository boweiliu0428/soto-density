module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace SotoDensity
open Filter Topology Asymptotics Finset

def modes {ι : Type*} (s : Finset ι) (a z : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ s, a i * z i ^ n

def diff (u : ℕ → ℂ) (n : ℕ) : ℂ := u (n+1) - u n

/-- Eliminate one mode at a time by subtracting a scalar multiple of the
original sequence from its shift. Equal bases are allowed. -/
theorem modes_converge {ι : Type*} (s : Finset ι) (z : ι → ℂ) (a : ι → ℂ)
    (h : Tendsto (diff (modes s a z)) atTop (𝓝 0)) :
    ∃ L, Tendsto (modes s a z) atTop (𝓝 L) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨0, ?_⟩
    simp [show modes ∅ a z = fun _ => 0 by funext n; simp [modes]]
  | @insert i s hi ih =>
    let u := modes (insert i s) a z
    by_cases hz : z i = 1
    · have eqn (n : ℕ) : u n = a i + modes s a z n := by simp [u,modes,hi,hz]
      have hd : Tendsto (diff (modes s a z)) atTop (𝓝 0) := by
        change Tendsto (diff u) atTop (𝓝 0) at h
        rwa [show diff u = diff (modes s a z) by funext n; simp [diff,eqn]] at h
      obtain ⟨L,hL⟩ := ih a hd
      exact ⟨a i + L, by simpa only [← eqn] using hL.const_add (a i)⟩
    · let b := fun j => a j * (z j - z i)
      have elim (n : ℕ) : modes s b z n = u (n+1) - z i * u n := by
        simp only [u,modes,b,sum_insert hi,pow_succ,mul_add,Finset.mul_sum]
        rw [show a i * (z i ^ n * z i) = z i * (a i * z i ^ n) by ring]
        rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      change Tendsto (diff u) atTop (𝓝 0) at h
      have hs := (tendsto_add_atTop_iff_nat 1).2 h
      have hb : Tendsto (diff (modes s b z)) atTop (𝓝 0) := by
        have e (n : ℕ) : diff (modes s b z) n = diff u (n+1) - z i * diff u n := by
          simp only [diff,elim]; ring
        rw [funext e]
        simpa only [mul_zero,sub_zero] using hs.sub (h.const_mul (z i))
      obtain ⟨L,hL⟩ := ih b hb
      have nz : 1-z i ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have e (n : ℕ) : (modes s b z n - diff u n)/(1-z i) = u n := by
        rw [elim, diff, div_eq_iff nz]; ring
      exact ⟨L/(1-z i), by simpa only [e,sub_zero] using (hL.sub h).div_const (1-z i)⟩

/-- The literal asymptotic-equivalence formulation, for arbitrary complex
coefficients and bases in the closed unit disk. -/
theorem converges_of_equivalent_modes (c : ℕ → ℂ) (hd : Tendsto (diff c) atTop (𝓝 0))
    {ι : Type*} (s : Finset ι) (a z : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (heq : c ~[atTop] modes s a z) : ∃ L, Tendsto c atTop (𝓝 L) := by
  have hb : modes s a z =O[atTop] (fun _ : ℕ => (1:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (∑ i ∈ s, ‖a i‖)
    apply Eventually.of_forall
    intro n
    simp only [norm_one,mul_one]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz i hi))
  have herr : Tendsto (fun n => c n - modes s a z n) atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (heq.isLittleO.trans_isBigO hb)
  have hshift := (tendsto_add_atTop_iff_nat 1).2 herr
  have hdiff : Tendsto (diff (modes s a z)) atTop (𝓝 0) := by
    have e (n : ℕ) : diff c n - ((c (n+1)-modes s a z (n+1))-(c n-modes s a z n)) =
        diff (modes s a z) n := by unfold diff; ring
    simpa only [e,sub_zero] using hd.sub (hshift.sub herr)
  obtain ⟨L,hL⟩ := modes_converge s z a hdiff
  exact ⟨L, by simpa using herr.add hL⟩

end SotoDensity

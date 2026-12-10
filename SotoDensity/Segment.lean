module

public import SotoDensity.Binary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SotoDensity
open Set MeasureTheory ProbabilityTheory

theorem continuous_mixture : Continuous mixture := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  change Continuous (fun p : Weight => ∫ x, f x ∂(bernoulliMeasure _ _ p))
  simp only [integral_bernoulliMeasure,smul_eq_mul]
  fun_prop

private theorem segment_image :
    segment = mixture '' (Icc (0 : Weight) half) := by
  ext μ
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,⟨p.property.1,hp⟩,rfl⟩
  · rintro ⟨p,⟨_,hp⟩,rfl⟩
    exact ⟨p,hp,rfl⟩

theorem segment_compact_connected : IsCompact segment ∧ IsConnected segment := by
  rw [segment_image]
  exact ⟨isCompact_Icc.image continuous_mixture,
    (isConnected_Icc (show (0:Weight) ≤ half from half.property.1)).image _ continuous_mixture.continuousOn⟩

/-- A rational mesh for the mixture weights. At denominator 2N every point
lies within one mesh step of a grid point of the half interval. -/
theorem mesh_bounds (N : ℕ) (hN : 0 < N) (p : Weight) (hp : (p:ℝ) ≤ 1/2) :
    ∃ j : ℕ, j ≤ N ∧ (j:ℝ)/(2*N) ≤ p ∧ (p:ℝ) < (j+1:ℝ)/(2*N) := by
  let j := ⌊(p:ℝ)*(2*N)⌋₊
  have hd : (0:ℝ) < 2*N := by positivity
  have hlo := Nat.floor_le (mul_nonneg p.property.1 hd.le)
  have hhi := Nat.lt_floor_add_one ((p:ℝ)*(2*N))
  change (j:ℝ) ≤ _ at hlo
  change _ < (j:ℝ)+1 at hhi
  refine ⟨j, ?_, (div_le_iff₀ hd).mpr hlo, (lt_div_iff₀ hd).mpr hhi⟩
  exact_mod_cast (show (j:ℝ) ≤ N by nlinarith [mul_le_mul_of_nonneg_right hp hd.le])

end SotoDensity

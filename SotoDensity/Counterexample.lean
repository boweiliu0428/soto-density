module

public import SotoDensity.Binary
public import SotoDensity.Modes
public import SotoDensity.Omega
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SotoDensity
open Filter Topology Set Asymptotics

/-- The specific consequence of Hellouin de Menibus–Sablik, Corollary 8
(February 2013 version), used in the note. This is a proposition, not an axiom. -/
def SegmentRealization : Prop := ∃ F : Rule, limitSet (evolution F) = segment

def HasFiniteModes (c : ℕ → ℝ) : Prop :=
  ∃ (k : ℕ) (a z : Fin k → ℂ), (∀ i, ‖z i‖ ≤ 1) ∧
    (fun n => (c n : ℂ)) ~[atTop] modes Finset.univ a z

private theorem in_segment (p : Weight) (hp : (p:ℝ) ≤ 1/2) : mixture p ∈ segment :=
  ⟨p,hp,rfl⟩

theorem constants_fixed (F : Rule) (realizes : limitSet (evolution F) = segment) :
    ∀ b, F.onConstant b = b := by
  have hinv := invariant_limitSet (evolution F) F.push F.continuous_push (fun _ => rfl)
  rw [realizes] at hinv
  have hz := in_segment 0 (by norm_num)
  have hpush : F.push (mixture 0) ∈ segment := hinv ▸ Set.mem_image_of_mem F.push hz
  obtain ⟨p,hp,ep⟩ := hpush
  have zeroFixed : F.onConstant false = false := by
    by_contra! h
    have he : F.onConstant false = true := by cases e : F.onConstant false <;> simp_all
    have hval := congrArg density ep
    rw [density_mixture,mixture,F.push_atoms,density_atoms,he] at hval
    cases F.onConstant true <;> norm_num at hval <;> linarith
  have hh := in_segment half (by exact le_rfl)
  rw [← hinv] at hh
  obtain ⟨μ,⟨q,_,rfl⟩,hq⟩ := hh
  have oneFixed : F.onConstant true = true := by
    by_contra! h
    have he : F.onConstant true = false := by cases e : F.onConstant true <;> simp_all
    have hval := congrArg density hq
    rw [density_mixture,mixture,F.push_atoms,density_atoms,zeroFixed,he] at hval
    norm_num [half] at hval
  intro b
  cases b <;> assumption

theorem emulator (F : Rule) (realizes : limitSet (evolution F) = segment) :
    Tendsto (change F ∘ evolution F) atTop (𝓝 0) := by
  apply observable_converges _ _ (event_continuous _ (flip_clopen F))
  intro μ hμ
  rw [realizes] at hμ
  obtain ⟨p,_,rfl⟩ := hμ
  exact change_mixture F (constants_fixed F realizes) p

theorem density_limits (F : Rule) (realizes : limitSet (evolution F) = segment) :
    limitSet (density ∘ evolution F) = Icc (0:ℝ) (1/2) := by
  rw [observable_limitSet _ density (event_continuous _ one_clopen), realizes]
  ext x
  constructor
  · rintro ⟨μ,⟨p,hp,rfl⟩,rfl⟩
    rw [density_mixture]
    exact ⟨p.property.1,hp⟩
  · rintro ⟨h₀,h₁⟩
    let p : Weight := ⟨x,h₀,by linarith⟩
    exact ⟨mixture p,in_segment p h₁,density_mixture p⟩

theorem density_steps (F : Rule) (realizes : limitSet (evolution F) = segment) :
    Tendsto (fun n => density (evolution F (n+1)) - density (evolution F n)) atTop (𝓝 0) := by
  have hc : Continuous density := event_continuous _ one_clopen
  apply observable_converges (evolution F) (fun μ => density (F.push μ)-density μ)
    ((hc.comp F.continuous_push).sub hc)
  intro μ hμ
  rw [realizes] at hμ
  obtain ⟨p,_,rfl⟩ := hμ
  simp only [mixture,F.push_atoms,constants_fixed F realizes,sub_self]

theorem excludes_modes (F : Rule) (realizes : limitSet (evolution F) = segment) :
    ¬ HasFiniteModes (density ∘ evolution F) := by
  rintro ⟨k,a,z,hz,he⟩
  let c := density ∘ evolution F
  have hd : Tendsto (diff (fun n => (c n:ℂ))) atTop (𝓝 0) := by
    rw [show diff (fun n => (c n:ℂ)) = Complex.ofReal ∘
        (fun n => density (evolution F (n+1))-density (evolution F n)) by
          funext n; simp [diff,c,Function.comp_def]]
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (density_steps F realizes))
  obtain ⟨L,hL⟩ := converges_of_equivalent_modes _ hd _ a z (fun i _ => hz i) he
  have hR : Tendsto c atTop (𝓝 L.re) := Complex.continuous_re.continuousAt.tendsto.comp hL
  have unique (x : ℝ) (hx : x ∈ limitSet c) : x = L.re :=
    eq_of_nhds_neBot (ClusterPt.mono hx hR)
  have ends := density_limits F realizes
  have h0 := unique 0 (by rw [show limitSet c = _ from ends]; constructor <;> norm_num)
  have h1 := unique (1/2) (by rw [show limitSet c = _ from ends]; constructor <;> norm_num)
  linarith

/-- For fair binary Bernoulli data the same rule emulates the identity, has
the whole prescribed interval as density cluster set, and refutes Conjecture 1
under asymptotic equivalence. The only external premise is the realization. -/
theorem soto_counterexample (hds : SegmentRealization) :
    ∃ F : Rule, Tendsto (change F ∘ evolution F) atTop (𝓝 0) ∧
      limitSet (density ∘ evolution F) = Icc (0:ℝ) (1/2) ∧
      ¬ HasFiniteModes (density ∘ evolution F) := by
  obtain ⟨F,hF⟩ := hds
  exact ⟨F,emulator F hF,density_limits F hF,excludes_modes F hF⟩

end SotoDensity

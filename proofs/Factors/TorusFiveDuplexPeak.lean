import TorusFiveDuplexCycle
import TorusFiveUniversalRecover
namespace Torus.Duplex
open Ovals Extension
variable {p a b j : ℕ}

open scoped Classical
variable {T:ℕ}

theorem shift (hp:p.Prime) (big:41≤p) :
    PeakPeriod p T ↔ ∀ n:ℕ, pattern (baseHeight p) (Corner p) (n+p*T) ↔
      pattern (baseHeight p) (Corner p) n := by
  unfold PeakPeriod
  simp only [sample hp big]
  simp only [Nat.mul_add,←Nat.add_assoc]
  refine ⟨?_,fun h k => h (1+p*k)⟩
  intro h n
  obtain ⟨x,hx,he⟩ := Nat.chineseRemainder (cod hp big) 1 n
  have pos : 0<x := by
    by_contra! no
    rw [show x=0 by omega] at hx
    have := hx.gcd_eq
    rw [Nat.gcd_zero_left,Nat.gcd_one_left] at this
    exact hp.ne_one this
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show 1≤x by omega)).mp hx.symm
  have eq : x=1+p*k := by omega
  rw [eq] at he
  exact (congruent (he.add_right (p*T))).symm.trans ((h k).trans (congruent he))

noncomputable def peak (p:ℕ) := if Corner p then baseHeight p else baseHeight p*6

theorem positive (p:ℕ) : 0<peak p := by
  unfold peak baseHeight
  split <;> positivity

theorem peak_iff (hp:p.Prime) (big:41≤p) : PeakPeriod p T ↔ peak p∣T := by
  have pos : 0<baseHeight p := by unfold baseHeight; positivity
  have co := (cod hp big).symm
  rw [shift hp big,cycle pos]
  have cancel {q:ℕ} (h:q∣baseHeight p*6) : q∣p*T ↔ q∣T :=
    ⟨(co.of_dvd_left h).dvd_of_dvd_mul_left,fun l => dvd_mul_of_dvd_right l _⟩
  rw [cancel (dvd_mul_right _ _),cancel dvd_rfl]
  unfold peak
  split
  · simp [*]
  · rename_i h
    simp only [h,false_or]
    exact ⟨And.right,fun a => ⟨(dvd_mul_right _ _).trans a,a⟩⟩

theorem peak_least (hp:p.Prime) (big:41≤p) :
    IsLeast {T:ℕ | 0<T ∧ PeakPeriod p T} (peak p) :=
  ⟨⟨positive p,(peak_iff hp big).mpr dvd_rfl⟩,
    fun _ h => Nat.le_of_dvd h.1 ((peak_iff hp big).mp h.2)⟩

theorem lower (hp:p.Prime) (big:41≤p) : peak p*p^2 ∣ exactFormula (6*p) := by
  have hm : 1<6 := by decide
  have large : 2*6<p := by omega
  obtain ⟨pos,_,e⟩ := middle_spec hm hp large
  have h := (progression_dvd hm hp pos large (six_range big)).mpr dvd_rfl
  have t : PeakPeriod p (middle 6 p) := fun k => by rw [h k]
  rw [e]
  exact Nat.mul_dvd_mul_right ((peak_iff hp big).mp t) _

#print axioms peak_iff
#print axioms peak_least
#print axioms lower
end Torus.Duplex

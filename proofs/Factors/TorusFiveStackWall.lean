import TorusFiveStackPairs
import TorusFiveTwinNearby
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}


theorem numerical_wall {q p m s : ℕ} (big:43≤q) (far:2*q≤p)
    (many:(q-2)*p≤m) (quad:m^2≤q*q*(2*s+m)) (budget:s*(q-1)+p*m≤p*p*(q+1)) :
    False := by
  have two : 2≤q := by omega
  have e := Nat.sub_add_cancel two
  have m1 : 4*(q*p)≤5*m := by nlinarith [congrArg (fun t => t*p) e]
  have m2 : 4*(q*q)≤3*m := by nlinarith
  have m3 : m^2≤8*q^2*s := by nlinarith [Nat.mul_le_mul_right m m2]
  have d : 16*p^2≤200*s := by
    apply Nat.le_of_mul_le_mul_left (c:=q^2) _ (by positivity)
    nlinarith only [Nat.pow_le_pow_left m1 2,m3]
  have cost : 42*s≤3*p^2 := by
    have d1 : 42*s≤s*(q-1) := by nlinarith [Nat.sub_add_cancel (by omega:1≤q)]
    have d2 : p*p*(q+1)=3*p*p+p*((q-2)*p) := by
      symm
      linear_combination (p^2)*e
    rw [d2] at budget
    nlinarith [Nat.mul_le_mul_left p many]
  nlinarith [show 0<p by omega]

theorem Grid.far (h : Grid q p f) (big:43≤q) (lt:q<p) : 2*q≤p := by
  by_contra! near
  by_cases e : q+4≤p
  · exact h.inconsistent (by omega) e near
  have x := (Tree.prime p).eq_two_or_odd
  have y := (Tree.prime q).eq_two_or_odd
  exact h.no_twin big (by omega)

theorem Grid.no_family (h : Grid q p f) (big:43≤q) (lt:q<p) (a : Family f V u z)
    (size:(q-2)*p≤V.card) : False :=
  numerical_wall big (h.far big lt) size (a.square_bound h) (a.budget h)

theorem Grid.wall (h : Grid q p f) (big:43≤q) (lt:q<p) :
    ¬Witness q p f ∧ ¬Witness p q f := by
  constructor
  · intro w
    obtain ⟨T⟩ := h.sheet w
    obtain ⟨V,size,data⟩ := T.concentrate h lt.ne
    exact h.no_family big lt data size
  intro w
  obtain ⟨T⟩ := h.swap.sheet w
  obtain ⟨V,size,data⟩ := T.concentrate h.swap lt.ne'
  have le : (q-2)*p≤(p-2)*q := by
    rw [Nat.sub_mul,Nat.sub_mul,mul_comm q]
    omega
  exact h.no_family big lt (u:=T.z) (z:=T.u) (V:=V) (fun i hi => (data i hi).symm)
    (le.trans size)

#print axioms Grid.wall
end Torus.Strips

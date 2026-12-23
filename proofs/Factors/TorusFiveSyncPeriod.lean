import TorusFiveSyncEnd
import TorusFiveBinaryLower
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}

theorem Feasible.asynchronous_all (h:Feasible 2 (a+1) (2*(a+1)-1) z)
    (ht:0<t) (lt:t<a) (base:Prefix 2 (a+1) t z) : ¬EveryFiber 2 (a+1) t z := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  by_cases e:a=t+2
  · rw [show a+1=1+t+1+1 by omega] at h base ⊢
    obtain ⟨f,v⟩ := base.tint
    intro g
    exact (g.split (a:=0) v h.lip).at_end v h
  let b:=a-(t+3)
  rw [show a+1=b+4+t by unfold b;omega] at h base ⊢
  exact h.asynchronous base

def Uneven (a:ℕ) (z:ℕ→ℤ) (t:ℕ) :=
  Prefix 2 (a+4) t z ∧ ¬Prefix 2 (a+4) (t+1) z ∧
  ¬EveryFiber 2 (a+4) t z ∧
  (t=1 → ∃ i j:ZMod 2, ((range (2^(a+4))).filter
    (fun x => (4:ℤ) ∣ z x-z (put i (put j 0)))).card=2^(a+2))

theorem Feasible.uneven (h:Feasible 2 (a+4) (2*(a+4)-1) z)
    (b:Prefix 2 (a+4) 1 z) : ∃ t, 0<t ∧ t≤a+2 ∧ Uneven a z t := by
  classical
  have g : ∃ t, ¬Prefix 2 (a+4) (t+1) z := ⟨a+2,h.last_change (by omega)⟩
  let t:=Nat.find g
  have m : t≤a+2 := Nat.find_min' g (h.last_change (by omega))
  have no : ¬Prefix 2 (a+4) (t+1) z := Nat.find_spec g
  have ht : 0<t := Nat.pos_of_ne_zero (fun e => no (by rw [e];exact b))
  have d : Prefix 2 (a+4) t z := by
    by_contra v
    have q : t≤t-1 := Nat.find_min' g (by rw [Nat.sub_add_cancel ht];exact v)
    omega
  refine ⟨t,ht,m,d,no,h.asynchronous_all ht (by omega) d,?_⟩
  intro e
  rw [e] at no
  exact h.binary_quarter b no

end Torus.Pencil

namespace Torus.BinaryThree
open Pencil
variable {a L:ℕ}

theorem period_uneven (per:SetPeriod (2^(a+4)*3) L)
    (short:¬2^(2*(a+4))*27 ∣ L) :
    ∃ z, Feasible 2 (a+4) (2*(a+4)-1) z ∧ ∃ t, 0<t ∧ t≤a+2 ∧ Uneven a z t := by
  have graph : Transversal (a+3) :=
    Classical.byContradiction fun no => short (obstruction_period (by omega) no per)
  obtain ⟨z,h,b⟩ := graph.critical (by omega)
  exact ⟨z,h,h.uneven b⟩

#print axioms Torus.Pencil.Feasible.uneven
#print axioms period_uneven
end Torus.BinaryThree

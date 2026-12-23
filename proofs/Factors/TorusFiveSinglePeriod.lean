import TorusFiveSingleScale
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}

def SmallerGraph (a t:ℕ) (z:ℕ→ℤ) :=
  ∃ r<2^(t+1),
    (∀ y<2^a, (2:ℤ)^(t+1) ∣ z y-z r ↔ (2:ℤ)^(t+1) ∣ (y:ℤ)-r) ∧
    ∃ w, Feasible 2 (a-(t+1)) (2*(a-(t+1))-1) w ∧
      Scaled 2 (a-(t+1)) (2*(t+1)) (fun x => z (r+2^(t+1)*x)) w

theorem Feasible.smaller_graph (h:Feasible 2 (a+2) (2*(a+2)-1) z) (le:t≤a)
    (b:Prefix 2 (a+2) t z) (change:¬Prefix 2 (a+2) (t+1) z) :
    SmallerGraph (a+2) t z := by
  have full := h.filled.lower le
  let k:=a-t
  rw [show a+2=k+1+t+1 by unfold k;omega] at h b change ⊢
  rw [show a+1=k+1+t by unfold k;omega] at full
  obtain ⟨f,v⟩ := b.tint
  obtain ⟨A,c⟩ := v.one_class (a:=k) h b (v.moves change) full
  rw [show 2*(k+1+t+1)-1=(2*(k+1)-1)+(t+1)+(t+1) by omega] at h
  have e : Patch k (t+1) (2*(k+1)-1) z f A :=
    c.extract (n:=2*(k+1)-1) (s:=t+1) h
      (by intro j e;rw [←Nat.succ.inj e];exact v) (by intro x hx ex j le lt;omega)
  obtain ⟨r,hr,fix,w,ok,g⟩ := e
  have fr : f r=A := by simpa using fix 0 (by positivity)
  have bound : r<2^(k+1+t+1) := hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  unfold SmallerGraph
  rw [show k+1+t+1-(t+1)=k+1 by omega,two_mul (t+1)]
  refine ⟨r,hr,?_,w,ok,g⟩
  intro y hy
  exact ⟨fun q => c.congr bound hy fr (((v.diff bound hy).mpr q).symm.trans fr),fun q => h.lip q⟩

end Torus.Pencil

namespace Torus.BinaryThree
open Pencil
variable {a L:ℕ}

theorem period_single (per:SetPeriod (2^(a+4)*3) L)
    (short:¬2^(2*(a+4))*27 ∣ L) :
    ∃ z, Feasible 2 (a+4) (2*(a+4)-1) z ∧ ∃ t, 0<t ∧ t≤a+2 ∧
      Prefix 2 (a+4) t z ∧ ¬Prefix 2 (a+4) (t+1) z ∧
      SingleDigit (a+4) t z ∧ SmallerGraph (a+4) t z := by
  obtain ⟨z,h,t,ht,le,b,c,_⟩ := period_uneven per short
  exact ⟨z,h,t,ht,le,b,c,h.single_bit le b c,h.smaller_graph le b c⟩

#print axioms Torus.Pencil.Feasible.smaller_graph
#print axioms period_single
end Torus.BinaryThree

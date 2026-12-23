import TorusFiveChainGridGuard
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section
variable (B:Board) {i j k:I23} {small:Bool} {pair w:ℕ} {d:ℤ} {s:List I23}

def Board.Live (small:Bool) (d:ℤ) (i:I23):Prop :=
  B.y i%2=0 ∧ (small=true→B.y i%4=if B.x i%2=0 then 0 else d)

def Board.Stored (small:Bool) (d:ℤ) (s:List I23) := ∀j∈s,B.Live small d j

theorem Board.wider (g:B.Stored small d s) (h:B.Live small d i) :
    B.Stored small d (i::s):=by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact g _ u

theorem Board.bar_safe (stage:B.Stage small) (g:B.Stored small d s)
    (h:B.Live small d i) (a:B.Go i pair)
    (b:i∉s) (c:k∉s) (ne:i≠k) :
    (bar small pair (s.map B.key) (B.key i)).testBit (B.key k)=false:=by
  induction s with
  | nil => exact B.bar_first a ne
  | cons j s ih =>
    rw [List.mem_cons,not_or] at b c
    have e:=g j List.mem_cons_self
    have p:=ih (fun u hu=>g u (List.mem_cons_of_mem _ hu)) b.2 c.2
    exact B.block stage h.1 e.1 (by
      intro st eq
      rw [h.2 st,e.2 st,show B.x j%2=B.x i%2 by omega]) b.1 ne (Ne.symm c.1) p

theorem Board.initial (k:I23) : fullBits.testBit (B.key k)=true:=by
  have sm:=B.key_lt k
  rw [fullBits,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true sm

theorem Board.safe (stage:B.Stage small) (g:B.Stored small d s)
    (h:B.Live small d i) (a:B.Go i pair)
    (b:i∉s) (c:k∉s) (ne:i≠k) (e:w.testBit (B.key k)=true) :
    (freeSet small pair (s.map B.key) (B.key i) w).testBit (B.key k)=true:=by
  rw [freeSet,Nat.testBit_and,Nat.testBit_xor,e,B.initial,
    B.bar_safe stage g h a b c ne]
  rfl

theorem Board.equal_key (e:B.key i=B.key j) :
    B.x i%16=B.x j%16 ∧ B.y i%64=B.y j%64:=by
  obtain ⟨x,y,hx,hy,f,fx,fy⟩:=coords (B.pt i)
  obtain ⟨u,v,hu,hv,g,gx,gy⟩:=coords (B.pt j)
  unfold key at e
  rw [f,g,ix,ix] at e
  unfold Board.x Board.y
  omega

theorem Board.separate (a:B.y i%2=0) (e:B.key i=B.key j) : i=j:=by
  by_contra n
  obtain ⟨u,v⟩:=B.equal_key e
  have h:=B.single n (by omega) 1 (by omega)
  rw [B.wt, show ((B.x j-B.x i)%16).toNat=0 by omega,
    show ((B.y j-B.y i)%16).toNat=0 by omega,show weight 0 0=16 by decide] at h
  have m:=B.max_band 0
  have p:=B.sum
  omega

#print axioms Board.safe
end

end Torus.Chain

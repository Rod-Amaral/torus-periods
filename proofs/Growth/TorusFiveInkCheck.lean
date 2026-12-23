import TorusFiveRelayCases
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

def live (p a b t:ℕ) : Bool :=
  t < p && (t*t)%p != (a*t*t+b*t)%p

def direct (p a b i j k:ℕ) : Bool :=
  let t:=i/4
  let x:=j/4
  let v:=k/4
  i%4 == j%4 && i%4+k%4 == 3 && t != x &&
    live p a b t && live p a b x && live p a b v &&
    (if i%4<2 then (t*x+a*v*v+b*v)%p == ((t+x)*v)%p
      else (a*t*x+v*v)%p == ((a*(t+x)+b)*v)%p)

def clause (p a b i j k:ℕ) : Bool :=
  direct p a b i j k || direct p a b j k i || direct p a b k i j

def opp (i:ℕ) := if i%2=0 then i+1 else i-1

def add (s i:ℕ):ℕ:=s ||| 2^i

inductive Cert where
  | clash (i:ℕ)
  | full
  | next (i j k:ℕ) (u:Cert)
  | branch (i:ℕ) (u v:Cert)

def Cert.run (p a b:ℕ) : Cert→ℕ→Bool
  | clash i,s => s.testBit i && s.testBit (opp i)
  | full,s => (List.range p).all fun t=> !live p a b t || (s.testBit (4*t+1) && s.testBit (4*t+3))
  | next i j k u,s =>
    s.testBit i && s.testBit j && clause p a b i j k && run p a b u (add s (opp k))
  | branch i u v,s => run p a b u (add s i) && run p a b v (add s (opp i))

def lit (C:ℕ→Bool) (i:ℕ) : Prop := C (i/2)=decide (i%2=1)
def OK (p a b:ℕ) (C:ℕ→Bool) :=
  ∀ i j k,direct p a b i j k=true→lit C i→lit C j→¬lit C k

def Holds (s:ℕ) (C:ℕ→Bool) := ∀ i,s.testBit i=true→lit C i

variable {C:ℕ→Bool}
theorem flip_lit (C:ℕ→Bool) (i:ℕ) : lit C (opp i) ↔ ¬lit C i := by
  have E:opp i/2=i/2:=by unfold opp;split <;> omega
  unfold lit
  rw [E]
  have H:opp i%2=1 ↔ ¬i%2=1:=by unfold opp;split <;> omega
  simp only [H,decide_not]
  cases C (i/2) <;> cases decide (i%2=1) <;> decide

theorem Holds.add_lit (h:Holds s C) (a:lit C i) : Holds (add s i) C := by
  intro j hj
  simp only [add,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with hj|rfl
  · exact h j hj
  exact a

theorem OK.step (h:OK p a b C) (c:clause p a b i j k=true) (l:lit C i) (r:lit C j) :
    lit C (opp k) := by
  apply (flip_lit C k).mpr
  intro x
  simp only [clause,Bool.or_eq_true] at c
  rcases c with (c|c)|c
  · exact h i j k c l r x
  · exact h j k i c r x l
  exact h k i j c x l r

def White (p a b:ℕ) (C:ℕ→Bool) :=
  ∀ t,live p a b t=true→C (2*t)=true ∧ C (2*t+1)=true

theorem Cert.sound (w:Cert) (h:OK p a b C) (c:w.run p a b s=true) (g:Holds s C) :
    White p a b C := by
  induction w generalizing s with
  | clash i =>
    simp only [run,Bool.and_eq_true] at c
    exact ((flip_lit C i).mp (g _ c.2) (g _ c.1)).elim
  | full =>
    intro t ht
    have H:t<p:=by simp [live] at ht;exact ht.1
    rw [run,List.all_eq_true] at c
    have P:=c t (List.mem_range.mpr H)
    simp only [ht,Bool.not_true,Bool.false_or,Bool.and_eq_true] at P
    have l:=g _ P.1
    have r:=g _ P.2
    simpa [lit,show (4*t+1)/2=2*t by omega,show (4*t+3)/2=2*t+1 by omega,
      show (4*t+1)%2=1 by omega,show (4*t+3)%2=1 by omega] using And.intro l r
  | next i j k u ih =>
    simp only [run,Bool.and_eq_true] at c
    exact ih c.2 (g.add_lit (h.step c.1.2 (g _ c.1.1.1) (g _ c.1.1.2)))
  | branch i u v ih jh =>
    simp only [run,Bool.and_eq_true] at c
    by_cases H: lit C i
    · exact ih c.1 (g.add_lit H)
    exact jh c.2 (g.add_lit ((flip_lit C i).mpr H))

def Mono (p a b:ℕ) : Prop :=
  ∃ t, ∀ C:ℕ→Bool, OK p a b C → C (2*t)=true → White p a b C

theorem Cert.mono (t:ℕ) (w:Cert) (c:w.run p a b (add 0 (4*t+1))=true) :
    Mono p a b := by
  refine ⟨t,fun C h e=>w.sound h c (Holds.add_lit ?_ ?_)⟩
  · intro j hj
    simp at hj
  simpa only [lit,show (4*t+1)/2=2*t by omega,show (4*t+1)%2=1 by omega,decide_true] using e

#print axioms Cert.sound

end Torus.Mirror.Spin.Ink

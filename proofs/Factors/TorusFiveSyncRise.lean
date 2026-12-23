import TorusFiveSyncBase
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}

theorem Distributed.binary_min (g:Distributed 2 a s t z)
    (h:Feasible 2 (a+1+t) (n+s+t) z) (hx:x<2^(a+1+t)) (b:ℕ) :
    (a+1)*2^(a+t) ≤ massAbove 2 b s (a+1+t) z x := by
  induction t generalizing z x with
  | zero => rw [Distributed] at g;exact CanCut.tail_min (n:=n) (s:=s) h g hx b
  | succ t ih =>
    rw [Distributed] at g
    obtain ⟨i,y,hy,rfl⟩ := breakdown hx
    apply le_trans _ (mass_step h.lip i (a+1+t) b s y)
    rw [←Nat.add_assoc a t 1,pow_succ',mul_left_comm]
    exact Nat.mul_le_mul_left 2 (ih (g i) (h.restrict i) hy)

theorem Linked.only_child (u:Linked 2 (a+1) s z f A) (h:Feasible 2 (a+1) n z)
    (small:n≤a+1+(s+b+1)) (hx:x<2^a) (ex:f (put i x)=A)
    (low:(b+2)*2^a≤2*massAbove 2 b s a (child z i) x) :
    groupSize 2 (a+1) f A ≤ groupSize 2 a (f ∘ put i) A := by
  have v := u.bill h.lip hx ex b
  have g := h.tail_cap small (put_lt i hx)
  omega

theorem EvenSplit.binary (E:EvenSplit 2 (b+1) (t+1+1) f)
    (v:Tint 2 (b+2+t+1+1) (t+1) z f)
    (h:Feasible 2 (b+2+t+1+1) (2*(b+2+t+1+1)-1) z) : False := by
  have g : Distributed 2 (b+1) (t+1+1) (t+1+1) z :=
    E.distribute v h (by intro A _ j hj e;omega)
  obtain ⟨A,large⟩ := most_color (b+2+t+1) f
  have u : Linked 2 (b+2+t+1+1) (t+1+1) z f A :=
    fun _ hx _ hy ex ey => (v.diff hx hy).mp (ex.trans ey.symm)
  obtain ⟨y,hy⟩ := card_pos.mp ((Nat.pow_pos (by decide:0<2)).trans_le large)
  obtain ⟨mem,eq⟩ := mem_filter.mp hy
  obtain ⟨i,x,hx,rfl⟩ := breakdown (mem_range.mp mem)
  rw [EvenSplit] at E
  have m := E.2 i
  rw [EvenSplit] at m
  rw [Distributed] at g
  apply (m.1.few A).not_ge
  apply large.trans
  apply u.only_child (b:=b) h (by omega) hx eq
  rw [show 2*(b+2+t+1+1)-1=(2*b+3)+(t+1+1)+(t+1)+1 by omega] at h
  have d := (g i).binary_min (h.restrict i) hx b
  rw [show b+2+t+1=b+1+(t+1)+1 by omega,pow_succ',mul_left_comm]
  rw [show b+1+1+(t+1)=b+1+(t+1)+1 by omega] at d
  exact Nat.mul_le_mul_left 2 d

#print axioms EvenSplit.binary
end Torus.Pencil

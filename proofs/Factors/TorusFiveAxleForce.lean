import TorusFiveAxleJoined
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem OneClass.forbidden (h:Feasible 2 (a+3+t) n z)
    (b:Prefix 2 (a+3+t) (t+1) z) (v:Tint 2 (a+3+t) (t+1) z f)
    (c:OneClass a (t+2) f A)
    (full:∀ x<2^(a+3+t), f x≠A → ∀ d≤2, load (a+3+t) d bit z x=2^(a+2+t)) : False := by
  induction t generalizing z f with
  | zero =>
    rw [OneClass] at c
    obtain ⟨i,l,li,c,o⟩:=c
    rw [OneClass] at c
    obtain ⟨R,S,sr,c,s⟩:=c
    rw [OneClass] at c
    exact Origin.impossible (a:=a) (A:=A) ⟨h,b,v,li,sr,o,c,s,full⟩
  | succ t ih =>
    rw [OneClass] at c
    obtain ⟨i,l,li,c,o⟩:=c
    rw [show a+1+(t+2)=a+3+t by omega] at o
    apply ih (h.subtree i) (b.down h.lip i) (v.down h.lip i) c
    intro x hx ne d hd
    have e : cross (a+3+t) d bit z i x=0 := by
      rw [cross_other li]
      apply sum_eq_zero
      intro y hy
      apply ite_eq_right
      intro g
      apply g.2
      have m := mem_range.mp hy
      have q := (v.diff (put_lt i hx) (put_lt l m)).mp (agree_two _ _ _ ne (o y m))
      exact (pow_dvd_pow _ (by omega:d+1≤t+1+1+1)).trans q
    have u:=full _ (put_lt i hx) ne d hd
    rw [←Nat.add_assoc,←Nat.add_assoc (a+2) t 1,load_step h.lip,e,pow_succ'] at u
    omega

theorem Feasible.first_changes (h:Feasible 2 (a+4) (2*(a+4)-1) z) :
    ¬Prefix 2 (a+4) 1 z := by
  intro b
  obtain ⟨t,ht,le,d,e,_⟩:=h.uneven b
  have g:=h.filled
  obtain ⟨f,v⟩:=d.tint
  have u:=g.lower le
  let k:=a+2-t
  rw [show a+4=k+1+t+1 by unfold k;omega] at h d e v
  rw [show a+3=k+1+t by unfold k;omega] at u
  obtain ⟨A,c⟩:=v.one_class (a:=k) h d (v.moves e) u
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [show k+1+(j+1)+1=k+3+j by omega] at h d v
  apply c.forbidden h d v
  intro x hx _ r hr
  rw [show k+3+j=a+4 by unfold k;omega,show k+2+j=a+3 by unfold k;omega] at *
  exact g x hx r (by omega)

#print axioms OneClass.forbidden
#print axioms Feasible.first_changes
end Torus.Pencil

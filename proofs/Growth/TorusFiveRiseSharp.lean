import TorusFiveRisePrefix
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


theorem Lag.next_pair (hz:Lip p z) (lt:d<a)
    (u:Lag p z d) (v:¬Lag p z (d+1)) :
    ∃x<p^a, ∃y<p^a, Exact p d ((y:ℤ)-x) ∧ Exact p d (z y-z x) := by
  induction d generalizing a z with
  | zero =>
    cases a with
    | zero=>omega
    | succ a=>
      have act:Active (root p z):=Classical.byContradiction fun g=>v (by
        rw [Lag];exact ⟨g,fun _=>trivial⟩)
      obtain ⟨i,l,ne⟩:=act
      have pos:=Nat.pow_pos (prime p).pos (n:=a)
      refine ⟨_,put_lt i pos,_,put_lt l pos,?_,?_⟩
      · rw [Exact,pow_zero,pow_one,←Int.modEq_iff_dvd (n:=(p:ℤ)),←ZMod.intCast_eq_intCast_iff,
          Int.cast_natCast,Int.cast_natCast,put_cast,put_cast]
        exact ⟨one_dvd _,fun e=>ne (congrArg (root p z) e)⟩
      rw [Exact,pow_zero,pow_one,←Int.modEq_iff_dvd (n:=(p:ℤ)),←ZMod.intCast_eq_intCast_iff,
        residue hz,residue hz]
      exact ⟨one_dvd _,ne⟩
  | succ d ih =>
    cases a with
    | zero=>omega
    | succ a=>
      rw [Lag] at u v
      obtain ⟨i,hi⟩:=not_forall.mp (fun w=>v ⟨u.1,w⟩)
      obtain ⟨x,hx,y,hy,f,e⟩:=ih (Lip.sub hz i) (Nat.lt_of_succ_lt_succ lt) (u.2 i) hi
      refine ⟨_,put_lt i hx,_,put_lt i hy,?_,?_⟩
      · rw [dx];exact sharp_mul f
      rw [dy hz];exact sharp_mul e

theorem first_lag (hz:Lip p z) (live:¬Quiet p a z) :
    ∃d<a,Lag p z d ∧ ¬Lag p z (d+1) := by
  classical
  have E:∃t,¬Lag p z t:=⟨a,fun v=>live (v.stop hz le_rfl)⟩
  have f:=Nat.find_spec E
  have le:=Nat.find_min' E (show ¬Lag p z a from fun v=>live (v.stop hz le_rfl))
  have pos:Nat.find E≠0:=by
    intro e
    rw [e] at f
    exact f trivial
  refine ⟨Nat.find E-1,by omega,?_,?_⟩
  · exact Classical.byContradiction (Nat.find_min E (show Nat.find E-1<Nat.find E by omega))
  rwa [Nat.sub_add_cancel (by omega:1≤Nat.find E)]

#print axioms Lag.next_pair

end Torus.Pencil

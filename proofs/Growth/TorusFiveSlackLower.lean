import TorusFiveSlackJoin
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


def Shortfall (p a b k:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :=
  ∃ x<p^(a+1), k*p^a≤p*waste p (a+1) b z x

theorem Shortfall.down (lip:Lip p z) (u:Shortfall p a b k (child z i)) :
    Shortfall p (a+1) b k z := by
  obtain ⟨x,hx,w⟩:=u
  refine ⟨put i x,put_lt i hx,?_⟩
  rw [pow_succ',mul_left_comm k p]
  exact Nat.mul_le_mul_left p (w.trans (waste_branch lip _ _ _ _))

theorem Shortfall.restore (lip:Lip p z) (q:Quiet p (a+1) z)
    (u:Shortfall p a b k (Torus.Tree.cut p (a+1) z)) : Shortfall p a (b+1) k z := by
  obtain ⟨x,hx,w⟩:=u
  exact ⟨x,hx,w.trans (Nat.mul_le_mul_left p (waste_shift lip q hx _))⟩

theorem Shortfall.add (u:Shortfall p a b k (child z i))
    (le:∀x<p^(a+1),p^(a+1)+p*waste p (a+1) b (child z i) x≤waste p (a+2) b z (put i x)) :
    Shortfall p (a+1) b (p+k) z := by
  obtain ⟨x,hx,w⟩:=u
  refine ⟨put i x,put_lt i hx,?_⟩
  rw [add_mul,mul_comm k,pow_succ',mul_assoc p (p^a),mul_comm (p^a) k,←mul_add]
  exact Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_left w _) (by simpa only [pow_succ'] using le x hx))

theorem Shortfall.weak (u:Shortfall p a b k z) (le:h≤k) : Shortfall p a b h z := by
  obtain ⟨x,hx,w⟩:=u
  exact ⟨x,hx,(Nat.mul_le_mul_right _ le).trans w⟩

theorem Feasible.short1 (odd:2<p) (u:Feasible p (a+1) (a+1+(b+1)) z) :
    Shortfall p a b p z := by
  obtain ⟨k,w⟩:=u.walk odd
  obtain ⟨x,hx,S,c,f⟩:=w.empty odd u
  obtain ⟨⟨d,r⟩,hd⟩:=card_pos.mp (c.symm ▸ w.positive : 0<S.card)
  obtain ⟨le,t⟩:=f _ hd
  refine ⟨x,hx,Nat.mul_le_mul_left _ (t.gap.trans ?_)⟩
  exact single_le_sum (f:=fun v:ℕ×F=>gap (a+1) v.1 v.2 z x) (fun _ _=>Nat.zero_le _)
    (allowed_iff.mpr ⟨by omega,.inl t.1⟩)


theorem Loss.gap (g:Loss p a d z x r) : 1≤Pencil.gap (a+1) d r z x := by
  obtain ⟨_,y,hy,u,w⟩:=g
  have:=le_gap hy u r
  omega

theorem short_two (v:Deficit p 1 b 1 z) : Shortfall p 1 b (p+1) z := by
  obtain ⟨x,hx,S,c,g,d,le,r,ne,w⟩:=v
  obtain ⟨⟨j,l⟩,rfl⟩:=card_eq_one.mp c
  obtain ⟨le',f⟩:=g (j,l) (mem_singleton_self _)
  have incl:({(d,r),(j,l)}:Finset (ℕ×F)) ⊆ Allowed p (b+1):=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨Nat.lt_succ_of_le le,.inl w.1⟩,⟨Nat.lt_succ_of_le le',.inl f.1⟩⟩
  have t:=waste_part (a:=2) (z:=z) (x:=x) incl
  rw [sum_insert ne,sum_singleton] at t
  refine ⟨x,hx,?_⟩
  rw [pow_one,mul_comm (p+1),add_comm p]
  exact Nat.mul_le_mul_left _ ((Nat.add_le_add w.gap (by simpa using f.gap)).trans t)

#print axioms short_two
#print axioms Feasible.short1

end Torus.Pencil

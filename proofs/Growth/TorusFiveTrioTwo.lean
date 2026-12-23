import TorusFiveTrioSlice
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem two_cost : heightIndex 3 2=5 := by
  rw [heightIndex,formula_odd_square 3 (prime 3) (by decide),Nat.factorization_pow_self (prime 3)]

theorem no_minor (h:Feasible 3 3 7 z) (W:Small z)
    (li:l≠i) (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j)
    (ne:color z l u≠color z i j) (one:freq z l (color z l u)=1) : False := by
  have flat:=small_flat h W
  have lt:multRow (root 3 (child z l)) u<multRow (root 3 (child z i)) j:=by
    have d:=at_least j t tj same
    rw [freq,←card_filter] at d one
    exact lt_of_eq_of_lt one d
  obtain ⟨s,w⟩:=(h.restrict i).slot act tj same
  obtain ⟨r,nr,alive,dif⟩:=crossing_slope h.lip flat (j:=j) (t:=u) li ne lt
  have q:=no_second (h.restrict i).lip (h.restrict i).free act j
  have q':=forbid_lower (a:=0) (n:=4) h flat nr alive act
  obtain ⟨x,hx,V⟩:=((h.restrict i).restrict j).short1 (a:=0) (b:=3) (by decide)
  have m:=(w x hx).branch h
  have g:=second_gap (a:=0) (n:=4) h flat nr alive act hx l u
  have le:3^(0+1)≤gap (0+3) 1 r z (put i (put j x)):=
    (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt dif)).trans g
  have b:=le_trans (Nat.add_le_add_right (Nat.add_le_add m.gap le) _)
    (corner_sum h.lip (b:=3) (by decide) hx nr m.1 q q')
  apply W
  exact ⟨_,put_lt i (put_lt j hx),by norm_num at b V ⊢; omega⟩

theorem small_lone (h:Feasible 3 3 7 z) (W:Small z)
    (y:Active (root 3 (child z l))) (g:Active (root 3 (child z s))) : s=l := by
  by_contra sl
  obtain ⟨i,u⟩:=not_forall.mp (small_not_all h W)
  have li:l≠i:=by rintro rfl;contradiction
  have si:s≠i:=by rintro rfl;contradiction
  obtain ⟨t,j,jt,e⟩:=(h.restrict l).duplicate (by decide)
  obtain ⟨a,b,ba,v⟩:=(h.restrict s).duplicate (by decide)
  have flat:=small_flat h W
  have p:=common_value (a:=1) h (by decide) (by rw [two_cost]) flat u li si sl jt e 0
  have q:=common_value (a:=1) h (by decide) (by rw [two_cost]) flat u si li (Ne.symm sl) ba v 0
  obtain ⟨w,nw⟩:∃w:T,color z s w≠color z s a:=by
    obtain ⟨k,c,hc⟩:=g
    by_cases v:color z s k=color z s a
    · exact ⟨c,fun a=>hc (v.trans a.symm)⟩
    exact ⟨k,v⟩
  exact no_minor h W sl y jt e (u:=w) (by rw [p,←q];exact nw) (at_one a b w ba v nw)

#print axioms small_lone

end Torus.Pencil.Trio

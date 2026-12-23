import TorusFiveArborGainTop
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {L:Label z}

theorem closePair (H:Slim b z) (P:openRay (frequent L) (single L) i):
    next z i (L.A i)=next z i (L.B i):=by
  by_contra N
  let r:=(next z i (L.B i)-next z i (L.A i))/(L.B i-L.A i)
  have D:=sub_ne_zero.mpr (L.diff i)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm N)) D
  have B:0<core (frequent L) (single L) i r:=by
    rcases cases3 r with a|a|a
    · contradiction
    · rw [a];exact P.1
    rw [a];exact P.2
  have W:=direct L H.good H.flat (j:=L.A i) (i:=i) nr B
  rw [load_step H.good.lip,L.cross H.good.lip H.flat,←put_zero (L.A i),
    load_step (Lip.sub H.good.lip i)] at W
  have U:cross 0 1 r (child z i) (L.A i) 0=0:=by omega
  apply no_match (L.diff i) (by decide:0<3^0) U
  apply first_match (Lip.sub H.good.lip i) (L.same i)
  simp only [child,put_zero]
  exact (div_mul_cancel₀ (next z i (L.B i)-next z i (L.A i)) D).symm

theorem richZero (H:Slim b z) (P:rich (frequent L) (single L) i)
    (E:color z i j=frequent L i) (N:r≠0):gap 2 2 r z (put i j.val)=0:=by
  have X:=deep_one_gap L H.good H.flat E (by decide:(1:T)≠0) P.1.1 P.2.1
  have Y:=deep_one_gap L H.good H.flat E (by decide:(2:T)≠0) P.1.2 P.2.2
  obtain ⟨k,nb,A⟩:=unit_gap L H.good (H.vary i) E (by decide:0<3^0)
  rw [put_zero,Nat.zero_add,Nat.zero_add] at A
  have D:=H.deep
  have sub:({(0,k),(1,1),(1,2),(2,r)}:Finset (ℕ×T))⊆Allowed 3 (b+1):=by
    simp only [insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl nb⟩,⟨by omega,.inl (by decide)⟩,⟨by omega,.inl (by decide)⟩,
      by omega,.inl N⟩
  have w:=waste_part (a:=2) (z:=z) (x:=put i j.val) sub
  rw [sum_insert (by simp),sum_insert (by simp [show (1:T)≠2 by decide]),
    sum_insert (by simp),sum_singleton] at w
  dsimp only at w
  have W:=H.bound _ (put_lt i (val_lt j))
  norm_num at A
  omega

def pile (z:ℕ→ℤ) (c r:T):ℕ:=
  (range 9).sup fun x=>if color z (x:T) ((x/3:ℕ):T)=c then load 2 2 r z x else 0

def pos (i j:T):ℕ:=put i j.val

theorem pos_in (i j:T):pos i j<3^2:=put_lt i (val_lt j)

theorem pos_color (i j:T):(pos i j:T)=i ∧ ((pos i j/3:ℕ):T)=j:=by
  revert i j
  decide

theorem split9 (x:ℕ) (hx:x<9):∃i j:T,x=pos i j:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown (show x<3^(1+1) from hx)
  exact ⟨i,(u:T),by unfold pos;rw [ZMod.val_natCast_of_lt (by simpa using U)]⟩

theorem pile_at (H:Slim b z) (E:color z i j=c) (r:T):
    pile z c r=peak 2 2 r z (put i j.val):=by
  have B (l t:T) (D:color z l t=c):load 2 2 r z (pos l t)≤pile z c r:=by
    unfold pile
    apply le_trans _ (le_sup (s:=range 9) (f:=fun x=>if color z (x:T) ((x/3:ℕ):T)=c then load 2 2 r z x else 0) (mem_range.mpr (pos_in l t)))
    simp only [(pos_color l t).1,(pos_color l t).2,D,↓reduceIte,le_refl]
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    obtain ⟨l,t,rfl⟩:=split9 x (mem_range.mp hx)
    simp only [(pos_color l t).1,(pos_color l t).2]
    split
    next f=>exact le_gap (pos_in l t) ((low_two H.good.lip H.flat i j l t).mpr (f.trans E.symm)) r
    exact Nat.zero_le _
  have W:gap 2 2 r z (put i j.val)≤pile z c r-load 2 2 r z (put i j.val):=by
    apply gap_le
    intro x hx D
    obtain ⟨l,t,rfl⟩:=split9 x hx
    have X:=B l t (((low_two H.good.lip H.flat i j l t).mp D).trans E)
    unfold pos at X ⊢
    omega
  have X:=B i j E
  unfold pos at X
  unfold peak
  omega

#print axioms closePair
#print axioms richZero
#print axioms pile_at

end Torus.Pencil.Trio.Gain

import TorusFiveWingConcentrate
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem one_tag (z:ℕ→ℤ) (h i:K) (p:ℤ) (w:K):
    tag z h i p 5 w≤hits z h i p 5:=by
  rw [←census z h i p 3]
  exact single_le_sum (f:=tag z h i p 5) (fun _ _=>Nat.zero_le _) (mem_univ w)

theorem encounter (M:Map') (U:v=i+1 ∨ v=i-1) (w t:K):
    ∃r:K,M v t≤beam M i w r ∧ M i w≤beam M v t r:=by
  rcases U with rfl|rfl
  · refine ⟨t-w,?_⟩
    rw [beam,beam,add_sub_cancel_right,show w+(t-w)=t by ring,show t-(t-w)=w by ring]
    omega
  refine ⟨w-t,?_⟩
  rw [beam,beam,sub_add_cancel,show t+(w-t)=w by ring,show w-(w-t)=t by ring]
  omega

theorem away (cap:FitsSlots 3 4 4 z)
    (U:v=i+1 ∨ v=i-1) (D:hits z h (i+1) p 5+hits z h (i-1) p 5≤1)
    (A:tag z h i p 5 w=4) (B:0<hits z h v p 5)
    (L:∀r,0<outside z h i (augment p 5 w) 4 r→ outside z h i (augment p 5 w) 4 r=27):
    False:=by
  obtain ⟨t,P⟩:∃t:K,0<tag z h v p 5 t:=by
    by_contra! H
    have V:=census z h v p 3
    change (∑t:K,tag z h v p 5 t)=hits z h v p 5 at V
    simp [fun t=>Nat.eq_zero_of_le_zero (H t)] at V
    omega
  obtain ⟨r,G,J⟩:=encounter (counts z h p 5) U w t
  have E:beam (counts z h p 5) i w r≤1:=
    (Nat.add_le_add (one_tag _ _ _ _ _) (one_tag _ _ _ _ _)).trans D
  have V:ActiveAt z h v (augment p 5 t) 4:=(active _ _ _ _ 4).mpr P
  have C:=cover_cost cap le_rfl V r (.inr rfl)
  have F:=at_digit z h i p 4 w r
  have O:=at_digit z h v p 4 t r
  change 0<counts z h p 5 v t at P
  change counts z h p 5 i w=4 at A
  norm_num at F O
  have:=L r (by omega)
  omega

theorem crash (cap:FitsSlots 3 4 4 z)
    (P:hits z h i p 4=9) (Q:81≤outside z h i p 2 0)
    (U:v=i+1 ∨ v=i-1) (T:hits z h v p 4=9) (W:81≤outside z h v p 2 0)
    (H:54≤bulk z (h+1) p 3+bulk z (h-1) p 3):False:=by
  obtain ⟨u,R,G,N,A,B,Z⟩:=pressure cap P Q U T W
  obtain ⟨w,J,S,L,E⟩:=final_row cap G N A B
  obtain ⟨Y,t,D⟩:=crowded cap T W
  have K':=force_zero cap P Q U D H
  have F:=at_digit z h i p 3 u 0
  norm_num at F
  rw [beam,add_zero,sub_zero] at F
  have O:counts z h p 4 (i+1) u+counts z h p 4 (i-1) u≤1:=by omega
  have V:ActiveAt z h i (augment (augment p 4 u) 5 w) 4:=
    (active _ _ _ _ 4).mpr (show 0<tag z h i (augment p 4 u) 5 w by omega)
  have C:=next_flow z h i 3 (keep (augment p 4 u) 3 w)
  rw [Z] at C
  exact away cap U O J (Y u) (concentrate cap L E V C)

#print axioms crash

end Torus.Pencil.Fuse.Wing

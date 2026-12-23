import TorusFiveWingCrowd
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem one_more (cap:FitsSlots 3 4 4 z) (P:hits z h i p 4=9)
    (Q:81≤outside z h i p 2 0) (U:v=i+1 ∨ v=i-1) (N:4≤tag z h v p 4 w)
    (r:K) (ne:r≠0):farther z h p 3 r≤15:=by
  obtain ⟨A,_⟩:=crowded cap P Q
  obtain ⟨u,T⟩:∃u:K,4≤beam (counts z h p 4) i u r:=by
    rcases U with rfl|rfl
    · refine ⟨w-r,?_⟩
      rw [beam,sub_add_cancel]
      exact N.trans (Nat.le_add_right _ _)
    refine ⟨w+r,?_⟩
    rw [beam,add_sub_cancel_right]
    exact N.trans (Nat.le_add_left _ _)
  have L:ActiveAt z h i (augment p 4 u) 3:=(active _ _ _ _ 3).mpr (A u)
  have H:=cover_cost cap (by decide:3≤4) L r (.inl ne)
  have J:=at_digit z h i p 3 u r
  change outside z h i (augment p 4 u) 3 r=farther z h p 3 r+3*beam (counts z h p 4) i u r at J
  omega

theorem census3 (z:ℕ→ℤ) (h:K) (p:ℤ):
    (∑u:K,strip z h p 3 u)=bulk z h p 3:=by
  unfold strip bulk
  rw [sum_comm]
  exact sum_congr rfl fun i _=>census z h i p 1

theorem total3 (z:ℕ→ℤ) (h:K) (p:ℤ):
    farther z h p 3 0+farther z h p 3 1+farther z h p 3 2=
    bulk z (h+1) p 3+bulk z (h-1) p 3:=by
  rw [←census3,←census3,sum3 _ 0,sum3 _ 0]
  simp only [farther,zero_add,neg_zero,show (0:K)-1=2 by decide,
      show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  omega

theorem force_zero (cap:FitsSlots 3 4 4 z) (P:hits z h i p 4=9)
    (Q:81≤outside z h i p 2 0) (U:v=i+1 ∨ v=i-1) (N:4≤tag z h v p 4 w)
    (H:54≤bulk z (h+1) p 3+bulk z (h-1) p 3):
    24≤farther z h p 3 0:=by
  have E:=total3 z h p
  have F:=one_more cap P Q U N 1 (by decide)
  have G:=one_more cap P Q U N 2 (by decide)
  omega

#print axioms force_zero

end Torus.Pencil.Fuse.Wing

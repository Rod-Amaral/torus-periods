import TorusFiveWingDigit
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem edge_split (H:k∈part z h i p (d+1) j u) (Q:l∈part z h i p (d+1) j v)
    (n:k≠l) (U:u≠v):∃r,r≠0 ∧ edge z h i j k l d r:=by
  obtain ⟨s,e⟩:=mem H
  obtain ⟨t,f⟩:=mem Q
  let r:K:=(v-u)/(l-k)
  have L:=sub_ne_zero.mpr n.symm
  refine ⟨r,div_ne_zero (sub_ne_zero.mpr U.symm) L,?_⟩
  unfold edge
  refine earns (h:=3) (X:=(l.val:ℤ)-k.val) (Y:=(v.val:ℤ)-u.val+3*(t-s))
    (by decide) ?_ ?_ ?_ ?_
  · simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simpa using L
  · rw [e,f,show 3+d=d+1+2 by omega];ring
  · simp [show (3:K)=0 by decide,r,div_mul_cancel₀ _ L]

theorem single (cap:FitsSlots 3 4 4 z) (n:l≠m)
    (H:edge z h i j k l d r) (Q:edge z h i j k m d w) (g:d≤4) (ne:r≠0):
    r≠w:=by
  rintro rfl
  have:=exclude cap (lt h i j k) (lt h i j l) H g (Or.inl ne)
    (lt h i j m) (Envelope.apart h i j n.symm)
  unfold edge at Q
  omega

theorem empty (H:d≤4) (cap:FitsSlots 3 4 4 z) (h i j:K) (p:ℤ) :
    arr z h i p (d+1) j 0=0 ∨ arr z h i p (d+1) j 1=0 ∨ arr z h i p (d+1) j 2=0:=by
  by_contra! h'
  unfold arr at h'
  obtain ⟨k,X⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.1)
  obtain ⟨l,Y⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.2.1)
  obtain ⟨m,Z⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.2.2)
  have kl:=diff X Y (by decide)
  have km:=diff X Z (by decide)
  have lm:=diff Y Z (by decide)
  obtain ⟨a,A,e⟩:=edge_split X Y kl (by decide)
  obtain ⟨b,B,f⟩:=edge_split X Z km (by decide)
  obtain ⟨c,C,g⟩:=edge_split Y Z lm (by decide)
  have U:=single cap lm e f H A
  have V:=single cap km (flip_edge e) g H A
  have W:=single cap kl (flip_edge f) (flip_edge g) H B
  exact (all_signs a b c 0 U V W).elim A (fun h=>h.elim B C)

theorem represent (cap:FitsSlots 3 4 4 z) (h i j:K) (p:ℤ) (g:d≤4):
    ∃a:Letter,Profile (arr z h i p (d+1)) j a:=
  profile _ _ (line_size z h i p (d+1) j) (empty g cap h i j p)

#print axioms represent

end Torus.Pencil.Fuse.Wing

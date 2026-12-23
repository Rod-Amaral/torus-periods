import TorusFiveEnvEdge
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

theorem all_signs : ∀u v w s:K,u≠v→u≠w→v≠w→u=s ∨ v=s ∨ w=s:=by decide +kernel

theorem no_three (cap:FitsSlots 3 4 4 z) (h i j:K) (p:ℤ) :
    matrix z h i p j 0=0 ∨ matrix z h i p j 1=0 ∨ matrix z h i p j 2=0:=by
  by_contra! h'
  unfold matrix at h'
  obtain ⟨k,X⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.1)
  obtain ⟨l,Y⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.2.1)
  obtain ⟨m,Z⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.2.2)
  have kl:=unequal X Y (by decide)
  have km:=unequal X Z (by decide)
  have lm:=unequal Y Z (by decide)
  obtain ⟨a,A,e⟩:=split_edge X Y kl (by decide)
  obtain ⟨b,B,f⟩:=split_edge X Z km (by decide)
  obtain ⟨c,C,g⟩:=split_edge Y Z lm (by decide)
  have U:=one_edge cap lm e f (by tauto)
  have V:=one_edge cap km (flip_edge e) g (by tauto)
  have W:=one_edge cap kl (flip_edge f) (flip_edge g) (by tauto)
  exact (all_signs a b c 0 U V W).elim A (fun h=>h.elim B C)

theorem triple (cap:FitsSlots 3 4 4 z) (N:matrix z h i p j u=3) (r:K) :
    ∃k∈lastSet z h i p j u,∃l,edge z h i j k l 4 r:=by
  have E:lastSet z h i p j u=univ:=eq_of_subset_of_card_le (subset_univ _)
    (by change _≤matrix _ _ _ _ _ _;rw [N,tri])
  have X (k:K):k∈lastSet z h i p j u:=E.symm ▸ mem_univ k
  obtain ⟨a,e⟩:=last_edge (X 0) (X 1) (by decide)
  obtain ⟨b,f⟩:=last_edge (X 0) (X 2) (by decide)
  obtain ⟨c,g⟩:=last_edge (X 1) (X 2) (by decide)
  have U:=one_edge cap (by decide) e f (Or.inl rfl)
  have V:=one_edge cap (by decide) (flip_edge e) g (Or.inl rfl)
  have W:=one_edge cap (by decide) (flip_edge f) (flip_edge g) (Or.inl rfl)
  rcases all_signs a b c r U V W with rfl|rfl|rfl
  · exact ⟨0,X _,1,e⟩
  · exact ⟨0,X _,2,f⟩
  · exact ⟨1,X _,2,g⟩

theorem full_beam (cap:FitsSlots 3 4 4 z) (H:k∈lastSet z h i p j u) (E:edge z h i j k l 4 r):
    beam (matrix z h i p) j u r=0 ∧ room z h i p r=3:=by
  have:=line_total H cap r l
  unfold edge at E
  unfold room
  omega

theorem admissible (cap:FitsSlots 3 4 4 z) (h i:K) (p:ℤ):
    Admits (matrix z h i p) (room z h i p):=by
  constructor
  · intro r;unfold room;omega
  · intro j u;exact (card_le_univ _).trans (ZMod.card 3).le
  · intro j u H r
    obtain ⟨k,Q⟩:=card_pos.mp H
    have:=line_total Q cap r k
    unfold room;omega
  · intro j u H
    obtain ⟨k,K',l,L',n⟩:=one_lt_card.mp H
    obtain ⟨r,R⟩:=last_edge K' L' n
    exact ⟨r,full_beam cap K' R⟩
  · intro j u H r
    obtain ⟨k,X,l,Y⟩:=triple cap H r
    exact full_beam cap X Y

#print axioms admissible
#print axioms no_three

end Torus.Pencil.Fuse.Envelope

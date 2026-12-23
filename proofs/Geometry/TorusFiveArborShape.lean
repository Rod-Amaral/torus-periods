import TorusFiveArborBeam
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem prohibit (G:Plan z B C) (hx:x<81) (hy:y<81)
    (busy:27≤power z x y d r) (hd:d≤B) (hr:r≠0 ∨ d=B)
    {t:ℕ} (ht:t<81) (ne:t≠y) : power z x t d r=0:=by
  obtain ⟨P,Q⟩:=G.valid hx (approved hd hr)
  have c:load 4 d r z x≤27:=P.trans Q
  have l:({y,t}:Finset ℕ)⊆range 81:=by simp [insert_subset_iff,hy,ht]
  have V:=sum_le_sum_of_subset_of_nonneg (f:=fun u=>power z x u d r) l (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair ne.symm] at V
  change ∑u∈range 81,power z x u d r≤27 at c
  omega

theorem separate (cap:Plan z B C) (n:l≠m)
    (H:edge z h i j k l d r) (Q:edge z h i j k m d w) (g:d≤B) (ne:r≠0 ∨ d=B):
    r≠w:=by
  rintro rfl
  have:=prohibit cap (lt h i j k) (lt h i j l) H g ne
    (lt h i j m) (Envelope.apart h i j n.symm)
  unfold edge at Q
  omega

theorem absent (H:d≤B) (cap:Plan z B C) (h i j:K) (p:ℤ) :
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
  have U:=separate cap lm e f H (.inl A)
  have V:=separate cap km (flip_edge e) g H (.inl A)
  have W:=separate cap kl (flip_edge f) (flip_edge g) H (.inl B)
  exact (all_signs a b c 0 U V W).elim A (fun h=>h.elim B C)

theorem representation (cap:Plan z B C) (h i j:K) (p:ℤ) (g:d≤B):
    ∃a:Letter,Profile (arr z h i p (d+1)) j a:=
  profile _ _ (line_size z h i p (d+1) j) (absent g cap h i j p)


theorem gather (cap:Plan z B C) (h i:K) (p:ℤ) (g:d≤B) :
    ∃R,Cells (arr z h i p (d+1)) R:=by
  choose L H using (fun j=>representation cap h i j p g)
  exact ⟨fun j=>kind (L j),fun j=>⟨L j,H j,rfl⟩⟩

#print axioms gather

end Torus.Pencil.Fuse.Arbor

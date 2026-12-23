import TorusFiveWingSix
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem totals (z:ℕ→ℤ) (h i:K) (p:ℤ) (u:K):
    beam (counts z h p 3) i u 0+beam (counts z h p 3) i u 1+
      beam (counts z h p 3) i u 2=hits z h (i+1) p 3+hits z h (i-1) p 3:=by
  have P:=census z h (i+1) p 1
  have Q:=census z h (i-1) p 1
  rw [sum3 _ u] at P Q
  norm_num at P Q
  simp only [beam,counts,add_zero,sub_zero,(by decide:∀w:K,w+2=w-1) u,
    (by decide:∀w:K,w-2=w+1) u]
  omega

theorem repeated (f:K→K):∃i:K,(f (i+1)=f i ∧ f (i-1)=f i) ∨ (f (i+1)≠f i ∧ f (i-1)≠f i):=by
  have D:=show ∀a b c:K,
      ((b=a ∧ c=a) ∨ (b≠a ∧ c≠a)) ∨ ((c=b ∧ a=b) ∨ (c≠b ∧ a≠b)) ∨
      ((a=c ∧ b=c) ∨ (a≠c ∧ b≠c)) by decide
  rcases D (f 0) (f 1) (f 2) with P|P|P
  · exact ⟨0,P⟩
  · exact ⟨1,P⟩
  exact ⟨2,P⟩

theorem tag_different (P:tag z h i p 3 u=6) (Q:hits z h i p 3=6) (D:v≠u):
    tag z h i p 3 v=0:=by
  have H:=census z h i p 1
  norm_num at H
  rw [sum3 _ u] at H
  rcases (by decide:∀u v:K,v≠u → v=u+1 ∨ v=u-1) u v D with rfl|rfl <;> omega

theorem no_six (cap:FitsSlots 3 4 4 z) (H:∀i:K,hits z h i p 2=9)
    (Q:∀i:K,hits z h i p 3=6 ∧ 0<outside z h i p 1 1 ∧ 0<outside z h i p 1 2)
    (W:36≤farther z h p 2 0) (Y:45≤bulk z (h+1) p 2+bulk z (h-1) p 2):False:=by
  have B (i:K):blocks (arr z h i p 1):=
    inherit_blocks cap (H i) (.inl (by rw [(Q i).1];decide))
  choose f Z using (fun i=>six cap (B i) (Q i).1 (Q i).2)
  obtain ⟨i,D⟩:=repeated f
  have G:beam (counts z h p 3) i (f i) 0=12 ∨ beam (counts z h p 3) i (f i) 0=0:=by
    simp only [beam,counts,add_zero,sub_zero]
    rcases D with ⟨A,C⟩|⟨A,C⟩
    · left
      have E:=Z (i+1)
      have F:=Z (i-1)
      rw [A] at E
      rw [C] at F
      omega
    right
    rw [tag_different (Z _) (Q _).1 A.symm,tag_different (Z _) (Q _).1 C.symm]
  have T:=totals z h i p (f i)
  rw [(Q _).1,(Q _).1] at T
  have P:=at_two cap (B i) (.inr (.inl (Q i).2.1)) (f i)
  dsimp only at P
  rw [Z] at P
  have U:=P (by decide)
  have L:=far_sum z h p
  omega

#print axioms no_six

end Torus.Pencil.Fuse.Wing

import TorusFiveArborLimitSix
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem small15 (S:survives6 (79,719,719) x y) (X:x≤27) (Y:y≤27) (Z:x+y≤30):False:=by
  have E:=S 2 9 30 (by decide)
  have F:=S 5 5 30 (by decide)
  have G:=S 4 7 21 (by decide)
  by_cases L:x/3≤2 ∨ y/3≤2
  · exact E (by omega) (by omega)
  by_cases R:x/3≤5 ∧ y/3≤5
  · exact F (by omega) (Or.inl R)
  exact G (by omega) (by omega)

theorem Ordinary.eitherMass (H:Ordinary z B C p x y)
    (Q:either6 (design6 z p x y) h u):
    bulk z h (augment p 2 u) 3=27 ∧ ∀v:K,sheet z (augment p 2 u) h v≤15:=by
  rcases Q with T|T
  · exact ⟨H.mass6 T,H.report T side6 otherSide6⟩
  exact ⟨H.mass6 T,H.report T otherSide6 side6⟩

theorem Ordinary.noMixed (H:Ordinary z B C p x y)
    (D:kind6 (design6 z p x y) h u 133 9 9 30)
    (A:either6 (design6 z p x y) (h+1) u) (B0:either6 (design6 z p x y) (h-1) u):
    False:=by
  let q:=augment p 2 u
  obtain ⟨V,F⟩:=H.eitherMass A
  obtain ⟨U,J⟩:=H.eitherMass B0
  obtain ⟨v,L,T⟩:∃v:K,sheet z q h v=15 ∧ local6 z C q h v=(79,719,719):=
    H.report D tiny6 tiny6
  have R:=limit6 (h:=h) H.site.state H.high (H.expense u) V U (show 0<sheet z q h v by omega)
  rw [T] at R
  apply small15 R (Nat.sub_le _ _ |>.trans (low_fund _ _ _ _ _))
    (Nat.sub_le _ _ |>.trans (low_fund _ _ _ _ _))
  have G:(∑w:K,sheet z q (h+1) w)=27:=(census3 z _ q).trans V
  have Z:(∑w:K,sheet z q (h-1) w)=27:=(census3 z _ q).trans U
  rw [sum3 _ v] at G Z
  have X:=F v
  have Y:=J v
  obtain ⟨I,K0⟩:=sheetLimit H.site.state H.high (show 0<sheet z q h v by omega)
  have N:=low_fund z C q 3 1
  have O:=low_fund z C q 3 2
  simp only [beam,(by decide:∀i:K,i+2=i-1) v,(by decide:∀i:K,i-2=i+1) v] at I K0 ⊢
  unfold q at *
  omega

theorem Ordinary.aligned (H:Ordinary z B C p x y):∃u:K,
    ∀h:K,kind6 (design6 z p x y) h u 666 9 9 30:=by
  obtain ⟨u,F|⟨h,L,A,D⟩⟩:=H.target
  · exact ⟨u,F⟩
  exact (H.noMixed L A D).elim

#print axioms Ordinary.aligned

end Torus.Pencil.Fuse.Arbor

import TorusFiveArborWindow
import TorusFiveArborJoin
import TorusFiveWingRegister
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

structure Plain (z:ℕ→ℤ) (h:K) : Prop where
  head : ¬Active (root 3 z)
  second : ¬Active (root 3 (child z h))

theorem common (lip:Lip 3 z) (P:Prefix 3 4 2 z) (h:K):Plain z h:=
  ⟨P.flat,(P.down lip h).flat⟩

theorem lateSite (H:Site 3 4 B z C) (A:Plain z h) (P:hits z h i p 3=9) (j:K):
    Active (root 3 (child (child (child z h) i) j)):=by
  have Q:¬Active (root 3 (child (child z h) i)):=by
    have D (k:K):z (put h (put i k.val)) ≡ p [ZMOD (3:ℤ)^3]:=by
      have W:=hit_all (d:=1) P k 0
      simp only [addr,ZMod.val_zero,put_zero] at W
      exact W
    rintro ⟨s,t,W⟩
    exact W (root_eq (down (Lip.sub H.ok.lip h) (down H.ok.lip ((D s).trans (D t).symm))))
  have T:=H.single (addr h i j 0)
  by_contra G
  rw [addr,shift_marks A.head,shift_marks A.second,shift_marks Q,Coding.marks,ite_eq_right G,Coding.marks] at T
  contradiction

#print axioms lateSite

theorem splitAt (H:Site 3 4 B z C) (A:Plain z h) (P:hits z h i p 3=9) (j u:K):
    arr z h i p 1 j u<3:=by
  by_contra! L
  have E:part z h i p 1 j u=univ:=eq_univ_of_card _ (by
    rw [ZMod.card]
    exact le_antisymm ((card_le_univ _).trans (ZMod.card 3).le) L)
  have D (k:K):z (addr h i j k) ≡ addDigit p 1 u [ZMOD (3:ℤ)^4]:=by
    have B:k∈part z h i p 1 j u:=by rw [E];exact mem_univ _
    exact (mem_filter.mp B).2
  obtain ⟨s,t,W⟩:=lateSite H A P j
  exact W (root_eq (down (Lip.sub (Lip.sub H.ok.lip h) i)
    (down (Lip.sub H.ok.lip h) (down H.ok.lip ((D s).trans (D t).symm)))))

theorem lastLetter (H:Site 3 4 B z C) (A:Plain z h) (P:hits z h i p 3=9)
    (U:Profile (arr z h i p 1) j a):kind a=5:=by
  have D:=full (d:=1) P j
  obtain ⟨u,F⟩:=U
  have L:=splitAt H A P j u
  rw [F 0,F 1,F 2,form_size] at D
  rw [F,sub_self] at L
  exact (by decide:∀a:Letter,qty a=3 → form a 0<3 → kind a=5) a D L

#print axioms splitAt
#print axioms lastLetter

end Torus.Pencil.Fuse.Arbor

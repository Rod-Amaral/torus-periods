import TorusFiveWingHue
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem second_flat (H:Feasible 3 4 9 z):∃c:K,∀h i:K,Trio.color z h i=c:=by
  have B:=Trio.no_first_trit H
  obtain ⟨h,m,c,V⟩:=Trio.wide_one_exception (a:=0) H B
  by_cases L:Trio.color z h m=c
  · refine ⟨c,fun l v=>?_⟩
    by_cases D:(l,v)=(h,m)
    · cases D;exact L
    exact V l v D
  let i:=m+1
  have T:i-1=m:=add_sub_cancel_right m 1
  obtain ⟨_,A,D,F⟩:=Group.trio i
  have I:=V h i (by rw [←T];simp [D])
  have J:=V h (i+1) (by rw [←T];simp [F])
  have C:Trio.color z h (i-1)≠Trio.color z h i:=by rw [T,I];exact L
  have Q:Trio.color z h (i+1)=Trio.color z h i:=J.trans I.symm
  have Y:Active (root 3 (child z h)):=⟨_,_,C⟩
  have O (v:K) (E:v=i ∨ v=i+1):hits (trim z) h v (refval z h i) 3=9:=by
    refine nine fun j k=>(reduction z _ (by decide:3≤8)).trans ?_
    exact Trio.twin_share (a:=0) H B Y A.symm Q v E
      (put_lt (a:=1) j (ZMod.val_lt k))
  obtain ⟨N,U⟩:=unequal_hue H C
  have Z:Unpaired (trim z) h i (refval z h i):=
    ⟨equal_hue H rfl,equal_hue H Q,N,U,fun g n j=>
      equal_hue H ((V g j (by simp [n])).trans I.symm),O _ (.inl rfl),O _ (.inr rfl)⟩
  exact False.elim (Z.impossible (Feasible.slots (b:=4) (by decide:0<4) H))

theorem first_two (H:Feasible 3 4 9 z):∃p:ℤ,∀h i:K,∀x:ℕ,z (put h (put i x)) ≡ p [ZMOD 9]:=by
  obtain ⟨c,W⟩:=second_flat H
  refine ⟨refval z 0 0,fun h i x=>?_⟩
  have E:=hue H 0 0 h i x 0 (by rw [W,W,add_zero])
  simpa [augment] using E

#print axioms second_flat
#print axioms first_two

end Torus.Pencil.Fuse.Wing

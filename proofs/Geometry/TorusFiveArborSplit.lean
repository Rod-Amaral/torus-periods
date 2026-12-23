import TorusFiveArborGuard
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

structure Early (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) :Prop where
  site : Site 3 4 B z C
  high : 3<B
  funds : Intact 3 4 2 C
  block : Block 0 B z

theorem early_of (S:Site 3 4 B z C) (g:3<B) (I:Intact 3 4 2 C) (P:Prefix 3 4 1 z)
    (L:Leftover 0 B z):Early z B C:=by
  refine ⟨S,g,I,?_,by omega,P.flat,fun i=>(S.step P.flat i).live,L⟩
  rw [show B+5+0=4+B+1 by omega]
  exact S.ok

theorem Early.hue (H:Early z B C) (h i l v:K) (x:ℕ) (u:K)
    (C:Trio.color z l v=Trio.color z h i+u):
    z (put l (put v x)) ≡ augment (refval z h i) 1 u [ZMOD 9]:=by
  have E:root 3 z l=root 3 z h:=Classical.byContradiction fun g=>H.block.flat ⟨l,h,g⟩
  have W:child z l (put v x) ≡ child z h (put i 0)+(u.val:ℤ) [ZMOD (3:ℕ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_add,residue (Lip.sub H.site.ok.lip l),residue (Lip.sub H.site.ok.lip h),
        Int.cast_natCast,ZMod.natCast_zmod_val]
    exact C
  rw [digit_div H.site.ok.lip l,E,augment,refval,digit_div H.site.ok.lip h,pow_one,show ((3:ℕ):ℤ)=3 by rfl,
      add_assoc _ _ (3*(u.val:ℤ)),←mul_add]
  exact ((Int.ModEq.mul_left' (c:=(3:ℤ)) W).add_left _)

theorem Early.equalHue (H:Early z B C)
    (C:Trio.color z l v=Trio.color z h i):
    hits z l v (refval z h i) 2=9:=by
  refine Wing.nine fun j k=>?_
  have S:=H.hue h i l v (put j k.val) 0 (by rw [add_zero,C])
  simp only [augment,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero] at S
  exact S

theorem Early.unequalHue (H:Early z B C)
    (C:Trio.color z l v≠Trio.color z h i):
    hits z l v (refval z h i) 2=0 ∧
    (tag z l v (refval z h i) 1 1=9 ∨ tag z l v (refval z h i) 1 2=9):=by
  let u:=Trio.color z l v-Trio.color z h i
  have N:u≠0:=sub_ne_zero.mpr C
  have G (j k:K):z (addr l v j k) ≡ augment (refval z h i) 1 u [ZMOD (3:ℤ)^2]:=
    (H.hue h i l v (put j k.val) u (by unfold u;ring))
  have J:tag z l v (refval z h i) 1 u=9:=Wing.nine G
  have U (j k:K):¬z (addr l v j k) ≡ refval z h i [ZMOD (3:ℤ)^2]:=by
    intro W
    have D:=Int.modEq_iff_dvd.mp (W.symm.trans (G j k))
    simp only [augment,add_sub_cancel_left] at D
    rcases digits u with F|F|F
    · contradiction
    · rw [F] at D;exact (by decide:¬(3:ℤ)^2 ∣ 3^1*((1:K).val:ℤ)) D
    rw [F] at D;exact (by decide:¬(3:ℤ)^2 ∣ 3^1*((2:K).val:ℤ)) D
  refine ⟨by simp only [hits,U,↓reduceIte,sum_const_zero],?_⟩
  rcases digits u with F|F|F
  · contradiction
  · left;exact F ▸ J
  right;exact F ▸ J


theorem Early.split (H:Early z B C):
    Prefix 3 4 2 z ∨ ∃h i:K,∃p:ℤ,Unpaired z h i p:=by
  obtain ⟨h,m,c,V⟩:=H.block.sparse
  by_cases L:Trio.color z h m=c
  · have E (l v:K):Trio.color z l v=c:=by
      by_cases W:(l,v)=(h,m)
      · cases W;exact L
      exact V l v W
    have D (x:ℕ) (hx:x<3^4):z x ≡ refval z 0 0 [ZMOD (3:ℤ)^2]:=by
      obtain ⟨l,y,hy,rfl⟩:=Torus.Pencil.breakdown hx
      obtain ⟨t,w,_,rfl⟩:=Torus.Pencil.breakdown hy
      have:=H.hue 0 0 l t w 0 (by rw [E,E,add_zero])
      simpa [augment] using this
    exact .inl (fun x hx y hy=>Int.modEq_iff_dvd.mp ((D x hx).trans (D y hy).symm))
  let i:=m+1
  have T:i-1=m:=add_sub_cancel_right m 1
  obtain ⟨_,A,D,F⟩:=Group.trio i
  have I:=V h i (by rw [←T];simp [D])
  have J:=V h (i+1) (by rw [←T];simp [F])
  have C:Trio.color z h (i-1)≠Trio.color z h i:=by rw [T,I];exact L
  have Q:Trio.color z h (i+1)=Trio.color z h i:=J.trans I.symm
  have Y:Active (root 3 (child z h)):=⟨_,_,C⟩
  have O (v:K) (E:v=i ∨ v=i+1):hits z h v (refval z h i) 3=9:=by
    have W:agreesElse z h i:=fun g n j=>(V g j (by simp [n])).trans I.symm
    refine Wing.nine fun j k=>?_
    exact together H.site H.block W Y A.symm Q E
      (put_lt (a:=1) j (ZMod.val_lt k))
  obtain ⟨N,U⟩:=H.unequalHue C
  have Z:Unpaired z h i (refval z h i):=
    ⟨H.equalHue rfl,H.equalHue Q,N,U,fun g n j=>
      H.equalHue ((V g j (by simp [n])).trans I.symm),O _ (.inl rfl),O _ (.inr rfl)⟩

  exact .inr ⟨h,i,_,Z⟩

#print axioms Early.split

end Torus.Pencil.Fuse.Arbor

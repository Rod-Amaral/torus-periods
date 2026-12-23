import TorusFiveArborMarked
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

variable {f:ℕ→K} {e:K}

theorem Marked.equal (H:Marked z B C i k e) (l a j t:K) (x y:ℕ):
    z (put l (put j x))≡z (put a (put t y)) [ZMOD (3:ℤ)^2] ↔
      Trio.color z l j=Trio.color z a t:=by
  have E:Lip 3 z:=H.site.ok.lip
  have F:root 3 z l=root 3 z a:=Classical.byContradiction fun P=>H.pre.flat ⟨l,a,P⟩
  rw [digit_div E l,digit_div E a,F,Int.modEq_iff_dvd,add_sub_add_left_eq_sub,
    ←mul_sub,show ((3:ℕ):ℤ)=3 from rfl,pow_succ' _ 1,
    mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0),←Int.modEq_iff_dvd,pow_one,
    show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue (Lip.sub E l),
    residue (Lip.sub E a)]
  rfl

theorem Marked.lone (H:Marked z B C i k e):∃p:ℤ,Lone z i k p:=by
  obtain ⟨_,A,D,F⟩:=Group.trio k
  let j:=k+1
  let t:=k-1
  have E:Trio.color z i j=e:=(H.color i j).mpr (by simp [j])
  have W:Trio.color z i t=Trio.color z i j:=((H.color i t).mpr (by simp [t])).trans E.symm
  have U:Trio.color z i k≠Trio.color z i j:=fun G=>(H.color i k).mp (G.trans E) rfl
  have Y:agreesElse z i j:=fun l L a=>((H.color l a).mpr (by simp [L])).trans E.symm
  have h:=H.site.ok
  let p:=z (put i (put j 0))
  have P:=toBlock H.site H.high H.pre H.left
  have T (a:K) (V:a=j ∨ a=t) (x:ℕ) (X:x<27):z (put i (put a x))≡p [ZMOD (3:ℤ)^3]:=
    together H.site P Y ⟨k,j,U⟩ F.symm W V X
  refine ⟨p,h.lip,H.pre,?_,fun x _ G=>U ((H.equal _ _ _ _ x 0).mp G)⟩
  intro l a N x X
  by_cases L:l=i
  · subst l
    apply T _ _ _ X
    have V:=mem_univ a
    rw [(Group.trio k).1] at V
    simp only [mem_insert,mem_singleton] at V
    exact V.resolve_left (fun Z=>N (by rw [Z]))
  have B0:=H.double L
  have I:z (put l 0)≡p [ZMOD (3:ℤ)^2]:=by
    have J:=(H.equal l i 0 j 0 0).mpr (Y l L 0)
    rwa [show put (0:K) 0=0 by decide] at J
  have G:z (put l 0)≡p [ZMOD (3:ℤ)^3]:=by
    refine h.match_large (P.live l) (by decide:0<2) B0 (S:={j,t}) (by simp [show j≠t from F])
      ?_ (Ne.symm L) I
    intro v hv u hu
    exact T v (by simpa only [mem_insert,mem_singleton] using hv) u hu
  exact (B0.mod_put h.lip (put_lt a X) (by decide:0<3^4)).trans G

def gap6 (a:ℕ):Prop:=a≤27 ∨ 75≤a

theorem markedSolid (H:Site 3 5 B z C) (g:3<B) (P:Prefix 3 5 1 z)
    (L:Leftover 1 B z) (V:Tint 3 5 1 z f)
    (I:∀x<243,f x=e → ∀d<3,∀r:K,r≠0 → C x d r=81)
    (U:offOne 3 f e) (Q:∀x<243,f x=e → ∀r:K,r≠0 → gap6 (C x 3 r)):Solid 3 5 f e:=by
  obtain ⟨a,b,W⟩:=U
  have R (z0:K) (N:z0≠a):f (put z0 0)=e:=by
    have E:=W z0 0 (by simp [N]) 0 (by decide)
    rwa [show put (0:K) 0=0 by decide] at E
  have T:Prefix 3 5 2 z:=by
    by_contra D
    obtain ⟨i,k,c,M⟩:=getMark H g P L D
    obtain ⟨p,F⟩:=M.lone
    obtain ⟨l,J,Z⟩:∃l:K,l≠i ∧ l≠a:=(by decide:∀i a:K,∃l:K,l≠i ∧ l≠a) _ _
    refine F.impossible J H g ?_ (Q _ (put_lt l (by decide:0<3^4)) (R l Z))
    intro w wi
    apply I _ (put_lt w (by decide:0<3^4))
    have U:=W w (b+1) (by simp) 0 (by decide)
    have E:=put_lt (b+1) (by decide:0<3^3)
    have G:=((F.fixed wi (by decide:0<81)).trans (F.fixed wi E).symm).of_dvd
      (pow_dvd_pow _ (by decide:2≤3))
    exact ((V.diff (put_lt w (by decide:0<3^4)) (put_lt w E)).mpr (Int.modEq_iff_dvd.mp G)).trans U
  intro x hx
  have Y:=put_lt (a+1) (by decide:0<3^4)
  exact ((V.diff hx Y).mpr (T _ hx _ Y)).trans (R _ (by simp))

#print axioms Marked.lone
#print axioms markedSolid

end Torus.Pencil.Fuse.Arbor

import TorusFiveArborLoneCount
import TorusFivePinAll
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

variable {f:ℕ→K} {e:K}

structure Marked (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (i k e:K):Prop where
  site : Site 3 5 B z C
  high : 3<B
  pre : Prefix 3 5 1 z
  left : Leftover 1 B z
  color : ∀l j:K,Trio.color z l j=e ↔ (l,j)≠(i,k)

theorem toBlock (H:Site 3 5 B z C) (g:3<B) (P:Prefix 3 5 1 z) (L:Leftover 1 B z):
    Block 1 B z:=by
  refine ⟨?_,by omega,P.flat,fun l=>(H.step P.flat l).live,L⟩
  rw [show B+5+1=5+B+1 by omega]
  exact H.ok

theorem getMark (H:Site 3 5 B z C) (g:3<B) (P:Prefix 3 5 1 z) (L:Leftover 1 B z)
    (N:¬Prefix 3 5 2 z):∃i k e:K,Marked z B C i k e:=by
  have W:=toBlock H g P L
  obtain ⟨i,k,e,E⟩:=W.sparse
  have D:Trio.color z i k≠e:=by
    intro U
    have V (a b:K):Trio.color z a b=e:=by
      by_cases Q:(a,b)=(i,k)
      · cases Q;exact U
      exact E a b Q
    apply N
    apply H.ok.live_join P.flat W.live
    intro l
    apply Trio.fixed_low (Lip.sub H.ok.lip l)
    rintro ⟨u,v,T⟩
    exact T ((V l u).trans (V l v).symm)
  refine ⟨i,k,e,H,g,P,L,fun l j=>⟨?_,E _ _⟩⟩
  rintro T U
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj U
  exact D T

theorem Marked.flat (H:Marked z B C i k e) (L:l≠i):¬Active (root 3 (child z l)):=by
  rintro ⟨u,v,V⟩
  exact V (((H.color l u).mpr (by simp [L])).trans ((H.color l v).mpr (by simp [L])).symm)

theorem Marked.atOne (H:Marked z B C i k e) (L:l≠i):
    ∃r:K,r≠0 ∧ (∀x<81,Torus.Tree.cross 4 1 r z l x=27) ∧
      ∀x<81,Torus.Tree.cross 4 1 1 z l x+Torus.Tree.cross 4 1 2 z l x=27:=by
  have V:Lip 3 z:=H.site.ok.lip
  have E:=oneCharge (i:=i) (k:=k) V H.pre L (fun a b=>by
    rw [(H.color l 0).mpr (by simp [L])]
    exact H.color a b)
  have D (r:K) (x:ℕ) (hx:x<81):Torus.Tree.cross 4 1 r z l x=Torus.Tree.cross 4 1 r z l 0:=
    Prefix.cross_eq V (Trio.fixed_low (Lip.sub V l) (H.flat L) 3) (a:=4) hx (by decide) r
  have Q (x:ℕ) (hx:x<81):Torus.Tree.cross 4 1 1 z l x+Torus.Tree.cross 4 1 2 z l x=27:=by
    rw [D 1 _ hx,D 2 _ hx];omega
  rcases E with ⟨A,_⟩|⟨_,A⟩
  · exact ⟨1,by decide,fun x hx=>(D 1 x hx).trans A,Q⟩
  exact ⟨2,by decide,fun x hx=>(D 2 x hx).trans A,Q⟩

theorem Marked.double (H:Marked z B C i k e) (L:l≠i):Prefix 3 4 2 (child z l):=by
  obtain ⟨r,N,G,U⟩:=H.atOne L
  have S:=H.site
  have W:=S.step H.pre.flat l
  have F:=H.flat L
  have h:=S.ok
  have M:Trio.Margin 2 (B+3) (child z l) r:=by
    refine ⟨?_,F,fun a=>(W.step F a).live,N,?_⟩
    · rw [show B+3+2=4+B+1 by omega];exact W.ok
    intro x hx
    have V:=load_any (d:=1) h.free (put_lt l hx) N
    rw [load_step h.lip,G _ hx] at V
    norm_num at V ⊢
    omega
  have V:Save 2 B (child z l):=by
    intro x hx
    have b:=H.left _ (put_lt l hx)
    have f:=delayed_branch h.lip l 4 B x
    have R:=U x hx
    rw [Trio.early,Trio.low_clear h.lip H.pre.flat (by decide:(1:K)≠0),
      Trio.low_clear h.lip H.pre.flat (by decide:(2:K)≠0),
      load_step h.lip (d:=1),load_step h.lip (d:=1)] at b
    rw [Trio.early]
    norm_num at f b ⊢
    omega
  have T:Feasible 3 4 (B+2+3) (child z l):=by
    rw [show B+2+3=4+B+1 by omega];exact W.ok
  exact M.outcome.resolve_right (V.exclude (a:=0) T F (by have:=H.high;omega) (by omega))

#print axioms Marked.double

end Torus.Pencil.Fuse.Arbor

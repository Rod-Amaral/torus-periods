import TorusFiveArborGlobeDigit
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}

theorem low_colors (H:Feasible 3 3 (n+1) z) (T:Tint 3 3 1 z f) (J:f 0=0):
    (∀i l u:F,tile z 0 i l u=if f (put i l.val)=u then 3 else 0) ∧
    (∀i:F,¬Function.Injective (fun l:F=>f (put i l.val))) ∧
    (∀v:F,(∀i l:F,f (put i l.val)=v)→Prefix 3 3 2 z):=by
  have K (i l:F) (x:ℕ) (X:x<3^1):f (put i (put l x))=f (put i l.val):=by
    have U:=T.down H.lip i
    apply (U.diff (put_lt l X) (show l.val<3^2 by have:=ZMod.val_lt l;omega)).mpr
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Torus.Tree.residue (Lip.sub H.lip i)]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro i l u
    have W:Wing.part (pad z) 0 i (centre z) 2 l u=univ.filter (fun _:F=>f (put i l.val)=u):=by
      ext k
      rw [member (d:=0) T J,K i l k.val (Trio.val_lt k)]
      rw [mem_filter,and_iff_right (mem_univ _)]
    rw [tile,arr,W]
    by_cases R:f (put i l.val)=u <;> simp [R,ZMod.card]
  · intro i I
    obtain ⟨v,w,N,B⟩:=(H.restrict i).duplicate (by decide)
    exact N (I ((root_iff (T.down H.lip i) _ _).mpr B))
  intro v R
  have D (x:ℕ) (X:x<3^3):f x=v:=by
    obtain ⟨i,w,W,rfl⟩:=breakdown X
    obtain ⟨l,t,U,rfl⟩:=breakdown W
    exact (K i l t U).trans (R i l)
  exact fun x X y Y=>(T.diff X Y).mp ((D x X).trans (D y Y).symm)

theorem low_cap (E:Account 3 3 b 2 z C) (D:d≤b) (R:r≠0):C 0 d r≤9:=
  (E.valid (x:=0) (by decide) (Window.approved D (.inl R))).2

theorem first (H:Feasible 3 3 (b+4) z) (E:Account 3 3 b 2 z C) (Q:¬Quiet 3 3 z)
    (B:3≤b):
    Prefix 3 3 2 z ∧ 6≤C 0 1 1 ∧ 6≤C 0 1 2:=by
  obtain ⟨P,X,Y⟩:=Torus.Pencil.Arbor.Depth.BranchRay.Early.low H E Q B
  obtain ⟨f,T,J⟩:=colored P
  obtain ⟨R,N,L⟩:=low_colors H T J
  have U:=padding H.lip E
  have W:=row_one U X Y B
  have M:panel z C 0=fun i u=>childKey (tile z 0 i) 3 3 u:=by
    funext i u
    rw [code U (by omega) P,X,Y]
  rw [M] at W
  obtain ⟨A,D,v,G⟩:=Torus.Pencil.Fuse.Arbor.BranchRay.first
    (f:=fun i l=>f (put i l.val)) R N (low_cap E (by omega) one_ne_zero)
      (low_cap E (by omega) (by decide:(2:F)≠0)) W
  exact ⟨L v G,A,D⟩

end Torus.Pencil.Arbor.Depth.Globe

import TorusFiveArborBranchRayGridSecond
import TorusFiveArborGlobeFirst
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
open Torus.Pencil.Fuse.Arbor.BranchRay

theorem choices (H:Feasible 3 3 (b+4) z) (E:Account 3 3 b 2 z C)
    (Q:¬Quiet 3 3 z) (B:3≤b) (P:Prefix 3 3 2 z) (i l:F):
    ∃g:F→F,Active g ∧ ¬Function.Injective g ∧ ∀u,tile z 1 i l u=#(univ.filter fun k=>g k=u):=by
  obtain ⟨f,T,J⟩:=colored P
  let g:=fun v:F=>f (put i (put l v.val))
  have U (v w:F):g v=g w ↔ root 3 (child (child z i) l) v=root 3 (child (child z i) l) w:=
    root_iff ((T.down H.lip i).down (Lip.sub H.lip i) l) v w
  refine ⟨g,?_,?_,?_⟩
  · obtain ⟨v,w,N⟩:=Torus.Pencil.Arbor.Depth.BranchRay.Early.live H E Q B P i l
    exact ⟨v,w,fun R=>N ((U v w).mp R)⟩
  · obtain ⟨v,w,N,A⟩:=((H.restrict i).restrict l).duplicate (by decide)
    exact fun I=>N (I ((U w v).mpr A))
  intro u
  unfold tile arr
  congr 1
  ext k
  rw [member (d:=1) T J,mem_filter,and_iff_right (mem_univ _)]

theorem small_beam (U:Valid b z C) (B:3≤b) (K:0<tile z 1 i l u) (R:r≠0):
    beam (tile z 1 i) l u r≤C 0 1 r/3:=by
  unfold tile arr at K
  obtain ⟨k,W⟩:=card_pos.mp K
  have E:=Window.lineCap W U r k (by omega) (.inl R)
  rw [caps U (by omega:1≤b) R] at E
  unfold tile
  omega

theorem classify (H:Feasible 3 3 (b+4) z) (E:Account 3 3 b 2 z C)
    (Q:¬Quiet 3 3 z) (B:3≤b) (i:F):
    ∃s:Fin 24,(s.val<12 ∨ (C 0 1 1=9 ∧ C 0 1 2=9)) ∧ panel z C 1 i=saved s:=by
  obtain ⟨P,X,Y⟩:=first H E Q B
  have K:=low_cap E (by omega:1≤b) one_ne_zero
  have L:=low_cap E (by omega:1≤b) (by decide:(2:F)≠0)
  have U:=padding H.lip E
  obtain ⟨s,S,J⟩:=second (x:=C 0 1 1/3) (y:=C 0 1 2/3) (by omega) (by omega)
    (choices H E Q B P i) (fun _ _ W=>⟨small_beam U B W one_ne_zero,small_beam U B W (by decide)⟩)
  refine ⟨s,by omega,?_⟩
  funext u
  rw [code U (by omega) P,J]

end Torus.Pencil.Arbor.Depth.Globe

import TorusFiveTwinGridTable
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

/-! A projection of a configuration, with available directions and their capacities. -/
structure Plate (m:ℕ) where
  z : Fin m → V
  useDir : U → Prop
  bound : U → ℕ
  inj : Function.Injective z
  allocation : ∀ i:Fin m,∀d:U,d≠0→useDir d→
    ∑ j ∈ univ.erase i, score (z j-z i) d ≤ bound d
  outside : ∀{i j k:Fin m} {d:U},useDir d→i≠j→Lead 8 (z k-z i) d→d≠0→
    Lead 8 (z j-z i) 0→Sixteen.det (z j-z i) (z k-z i)≠0

variable (B:Plate m)
abbrev Plate.vec (i j:Fin m) := B.z j-B.z i

def Plate.top (i:Fin m) := digit 1 (B.z i)
def Plate.mark (i:Fin m) := digit 2 (B.z i)
def Plate.bit (i:Fin m) := digit 4 (B.z i)
def Plate.suit (d:U) := univ.filter (fun i=>B.top i=d)
def Plate.cell (d e:U) := (B.suit d).filter (fun i=>B.mark i=e)
def Plate.n (d:U) := (B.suit d).card
def Plate.cnt (d e:U) := (B.cell d e).card

theorem Plate.pos (e:U) : 0 < B.n e ↔ ∃i,B.top i=e:=by simp [n,suit,card_pos,Finset.Nonempty]
theorem Plate.on (e f:U) : 0 < B.cnt e f ↔ ∃i,B.top i=e ∧ B.mark i=f:=by
  simp [cnt,cell,suit,card_pos,Finset.Nonempty]

theorem Plate.prim (h:B.top j=B.top i+d) : Lead 8 (B.vec i j) d:=by
  have E:=first (B.z j) (B.z i)
  change Lead 8 _ (B.top j-B.top i) at E
  rwa [h,add_sub_cancel_left] at E
theorem Plate.snd (h:B.top j=B.top i) (g:B.mark j=B.mark i+d) : Lead 4 (B.vec i j) d:=by
  have E:=second (B.prim (show B.top j=B.top i+0 by simpa using h))
  change Lead 4 _ (B.mark j-B.mark i) at E
  rwa [g,add_sub_cancel_left] at E
theorem Plate.trd (h:B.top j=B.top i) (g:B.mark j=B.mark i) (t:B.bit j=B.bit i+d) :
    Lead 2 (B.vec i j) d:=by
  have E:=third (B.snd h (show B.mark j=B.mark i+0 by simpa using g))
  change Lead 2 _ (B.bit j-B.bit i) at E
  rwa [t,add_sub_cancel_left] at E
theorem Plate.ne (h:Lead a (B.vec i j) d) (hd:d≠0) : i≠j:=by
  rintro rfl
  exact h.ne hd (sub_self _)



theorem Plate.cat (i j k:Fin m) : B.vec j k+B.vec i j=B.vec i k:=sub_add_sub_cancel _ _ _
theorem Plate.lcut (i j k:Fin m) : B.vec i k-B.vec i j=B.vec j k:=sub_sub_sub_cancel_right _ _ _
theorem Plate.rcut (i j k:Fin m) : B.vec k i-B.vec j i=B.vec k j:=by unfold vec;abel

def Plate.pair (a d:U) :=
  ∃i j:Fin m,B.top i=a ∧ B.top j=a ∧ B.mark j=B.mark i+d
def Plate.thin (a d:U) := ∀e:U,e≠0→B.pair a e→e=d
def Plate.dbl (a x e:U) := ∃i j:Fin m,B.top i=a ∧ B.top j=a ∧
  B.mark i=x ∧ B.mark j=x ∧ B.bit j=B.bit i+e

theorem Plate.abroad (u:B.top i=f) (w:B.top k=f+d) : Lead 8 (B.vec i k) d:=
  B.prim (by rw [u,w])



theorem Plate.mem (i:Fin m) (f g:U) : i ∈ B.cell f g ↔ B.top i=f ∧ B.mark i=g:=by
  simp [Plate.cell,Plate.suit]

theorem Plate.edge (a:0<B.cnt u v) (b:0<B.cnt u (v+d)) : B.pair u d:=by
  obtain ⟨i,hi,mi⟩:=(B.on _ _).mp a
  obtain ⟨j,hj,mj⟩:=(B.on _ _).mp b
  exact ⟨i,j,hi,hj,by rw [mi,mj]⟩

abbrev X : U := (0,1)
abbrev Y : U := (1,0)
abbrev Z : U := (1,1)

structure Short (B:Plate m) : Prop where
  le : m≤14
  all : ∀d,B.useDir d
  vertical : B.bound X=lim m
  horizontal : ∀d:U,d≠0→d≠X→B.bound d=8

structure Long (B:Plate m) : Prop where
  all : ∀d:U,d.2=1→B.useDir d
  max : ∀d:U,d.2=1→B.bound d=8

theorem Short.ax {B:Plate m} (h:Short B) (nd:d≠0) : B.bound d≤8:=by
  by_cases e:d=X
  · rw [e,h.vertical,lim];have s:=h.le;omega
  rw [h.horizontal _ nd e]

#print axioms Plate.trd

end Torus.Weave

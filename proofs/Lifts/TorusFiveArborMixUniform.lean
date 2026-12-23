import TorusFiveArborMixWhole
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Torus.Mirror Torus.Mirror.Spin Torus.TwoRows
variable {e h:ZMod p→ι}

open Torus.Mirror.Spin.Mixing
variable {S T:Finset (ZMod p)} {c₀ l₀:ℕ}

variable [Fintype ι]

def Uniform (p:ℕ) [Fact p.Prime] (f:ι→Point):Prop:=
  ∀i,∃A,Curve f univ (bottom p f i) A

theorem Whole.uniform (G:Whole p m (q^b*s) f) (Q:q.Prime) (M:0<m*s) (D:q∣m*s)
    (P:Big (m*s) p):Uniform p f:=by
  have E:0<m:=Nat.pos_of_mul_pos_right M
  have R:2<p:=by have:=P.1;omega
  intro i
  obtain ⟨A,L⟩:=G.one E R i
  refine ⟨A,L.poly,?_,?_⟩
  · intro x
    obtain ⟨l,_,K⟩:=L.get x
    exact ⟨l,mem_univ _,K⟩
  intro j _ Y
  obtain ⟨B,T⟩:=G.one E R j
  rw [Y] at T
  rw [G.unique Q M D P L T]
  exact T.lies _ (mem_cell j) Y

theorem Uniform.eq (G:Uniform p f) (i j:ι):
    shade p (p^2) f i=shade p (p^2) f j ↔
      (first p f i,bottom p f i)=(first p f j,bottom p f j):=by
  constructor
  · intro E
    have H:=equivalent E
    exact Prod.ext H.1 H.2.1
  intro H
  obtain ⟨X,Y⟩:=Prod.mk.inj H
  obtain ⟨A,L⟩:=G i
  apply identical
  exact ⟨X,Y,by rw [L.lies i (mem_univ _) rfl,L.lies j (mem_univ _) Y.symm,X]⟩

theorem image_card {α β:Type} [DecidableEq α] [DecidableEq β] {g:ι→α} {h:ι→β}
    (K:∀i j,g i=g j ↔ h i=h j):
    (univ.image g).card=(univ.image h).card:=by
  have E (a:α) (I:a∈univ.image g):∃i,g i=a:=by
    obtain ⟨i,_,T⟩:=mem_image.mp I
    exact ⟨i,T⟩
  choose e H using E
  apply card_bij (fun a I=>h (e a I))
  · exact fun _ _=>mem_image_of_mem _ (mem_univ _)
  · intro a I b J W
    exact (H _ I).symm.trans (((K _ _).mpr W).trans (H _ J))
  intro b J
  obtain ⟨i,_,rfl⟩:=mem_image.mp J
  exact ⟨g i,mem_image_of_mem _ (mem_univ _),(K _ _).mp (H _ _)⟩

theorem Uniform.count (G:Uniform p f):
    (support p (p^2) f).card=p*(univ.image (bottom p f)).card:=by
  have E:univ.image (fun i=>(first p f i,bottom p f i))=
      (univ:Finset (ZMod p))×ˢuniv.image (bottom p f):=by
    ext ⟨x,y⟩
    constructor
    · intro I
      obtain ⟨i,_,E⟩:=mem_image.mp I
      exact mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_univ _,congrArg Prod.snd E⟩⟩
    intro I
    obtain ⟨i,_,rfl⟩:=mem_image.mp (mem_product.mp I).2
    obtain ⟨A,L⟩:=G i
    obtain ⟨j,J,R⟩:=L.get x
    exact mem_image.mpr ⟨j,J,Prod.ext R.1 R.2.1⟩
  rw [support,image_card (h:=fun i=>(first p f i,bottom p f i)) G.eq,E,card_product,
    card_univ,ZMod.card]

#print axioms Uniform.count

end Torus.Projection.Box.Copies.Secant

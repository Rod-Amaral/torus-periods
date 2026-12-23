import TorusFiveArborUltraCopy
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}


def cloned (R:ι→ι→Prop) (x y:ι×ℕ) := R x.1 y.1

theorem projection {W:Finset (ι×ℕ)} (H:Clique (cloned R) W) : Clique R (W.image Prod.fst) := by
  intro u U v V N
  obtain ⟨x,X,rfl⟩:=mem_image.mp U
  obtain ⟨y,Y,rfl⟩:=mem_image.mp V
  exact H _ X _ Y (ne_of_apply_ne Prod.fst N)

theorem sizes (B:Bound R E w k) {V:Finset (ι×ℕ)} (L:V⊆copies E w)
    (H:Clique (cloned R) V) : V.card≤k:=by
  have K:V⊆copies (V.image Prod.fst) w:=fun _ U=>
    mem_copies.mpr ⟨mem_image_of_mem _ U,(mem_copies.mp (L U)).2⟩
  have F:=card_le_card K
  rw [copies_card] at F
  apply F.trans
  apply B _ _ (projection H)
  intro x X
  obtain ⟨v,V,rfl⟩:=mem_image.mp X
  exact (mem_copies.mp (L V)).1

theorem extend (G:∀i∈E,R i i) (K:0<k)
    (D:Coloring (cloned R) (copies E w) k):
    ∃T⊆E,Clique (Opp R) T ∧ ∀S⊆E,Clique R S → ∑i∈S,w i=k →
      ∃i∈S,i∈T ∧ 0<w i :=by
  obtain ⟨T,U,C,H⟩:=D.hit K
  have I:T.image Prod.fst⊆E:=by
    intro x X
    obtain ⟨y,Y,rfl⟩:=mem_image.mp X
    exact (mem_copies.mp (U Y)).1
  refine ⟨_,I,projection (R:=Opp R) C,?_⟩
  intro S L A B
  have Y:copies S w⊆copies E w:=by
    intro x X
    obtain ⟨P,Q⟩:=mem_copies.mp X
    exact mem_copies.mpr ⟨L P,Q⟩
  have W:Clique (cloned R) (copies S w):=by
    intro u X v Z _
    have P:=(mem_copies.mp X).1
    have Q:=(mem_copies.mp Z).1
    by_cases M:u.1=v.1
    · exact show R u.1 v.1 by rw [M];exact G _ (L Q)
    exact A _ P _ Q M
  obtain ⟨x,X,M⟩:=H _ Y W ((copies_card _ _).trans B)
  obtain ⟨P,Q⟩:=mem_copies.mp X
  exact ⟨_,P,mem_image_of_mem _ M,(Nat.zero_le _).trans_lt Q⟩

theorem perfect (A:Tree X) (B:Tree Y) (G:∀i∈E,Conflict X Y c i i):
    Perfect (Conflict X Y c) E := by
  intro w k N H
  let f:ι×ℕ→ι×ℕ→ℕ:=fun u v=>X u.1 v.1
  let g:ι×ℕ→ι×ℕ→ℕ:=fun u v=>Y u.1 v.1
  have I:Tree f:=⟨fun _ _=>A.swap _ _,fun _ _ _=>A.through _ _ _⟩
  have J:Tree g:=⟨fun _ _=>B.swap _ _,fun _ _ _=>B.through _ _ _⟩
  exact extend G N (color (c:=c ∘ Prod.fst) I J (fun _ L D=>sizes H L D))

end Threshold

end Torus.Decomposition

import TorusFiveArborPanelColors
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

variable {f g : ZMod p → ZMod p} {S T:Finset (ZMod p)}

theorem Window.some (G:Window p n t z) (L:∀i x:ZMod p,face t z i x=a ∨ face t z i x=b) :
    Common t z a := by
  intro i
  obtain ⟨x,y,K⟩:=G.varied i
  rcases L i x with X|X
  · exact ⟨x,mem_filter.mpr ⟨mem_univ _,X⟩⟩
  rcases L i y with Y|Y
  · exact ⟨y,mem_filter.mpr ⟨mem_univ _,Y⟩⟩
  exact False.elim (K (X.trans Y.symm))

theorem Window.more (G:Window p n t z) (a b:ZMod p) :
    ∃i x:ZMod p,face t z i x≠a ∧ face t z i x≠b := by
  by_contra! L
  have E (i x:ZMod p):face t z i x=a ∨ face t z i x=b:=or_iff_not_imp_left.mpr (L i x)
  obtain ⟨x,y,K⟩:=G.varied 0
  have N:a≠b:=by
    intro e
    subst b
    have F (v:ZMod p):face t z 0 v=a:=by simpa using E 0 v
    exact K ((F x).trans (F y).symm)
  have A:=G.some E
  have B:=G.some fun i x=>(E i x).symm
  let T:=univ.filter fun i=>p<2*(cells t z a i).card
  have P:=G.popular A B N (T:=T) fun _ I=>(mem_filter.mp I).2
  have R:2*(univ \ T).card<p:=by
    apply G.popular B A N.symm
    intro i I
    have V:¬p<2*(cells t z a i).card:=fun h=>(mem_sdiff.mp I).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have D:cells t z a i ∪ cells t z b i = univ:=by
      ext w
      simp only [cells,mem_union,mem_filter,mem_univ,true_and,iff_true]
      exact E i w
    have Z:=card_union_le (cells t z a i) (cells t z b i)
    rw [D,card_univ,ZMod.card] at Z
    obtain ⟨m,M⟩:=(prime p).odd_of_ne_two (ne_of_gt G.odd)
    omega
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card] at R
  omega

theorem Window.three (G:Window p n t z) :
    ∃i x y j w:ZMod p, face t z i x≠face t z i y ∧
      face t z j w≠face t z i x ∧ face t z j w≠face t z i y := by
  obtain ⟨x,y,K⟩:=G.varied 0
  obtain ⟨j,w,X,Y⟩:=G.more (face t z 0 x) (face t z 0 y)
  exact ⟨_,_,_,_,_,K,X,Y⟩

end Torus.Chain.Panel

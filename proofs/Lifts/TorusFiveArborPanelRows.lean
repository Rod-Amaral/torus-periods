import TorusFiveArborPanelDigit
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

variable {f g : ZMod p → ZMod p} {S T:Finset (ZMod p)}

structure Window (p n t:ℕ) [Fact p.Prime] (z:ℕ→ℤ) : Prop where
  odd : 2<p
  good : Feasible p 2 n z
  short : Short p 2 (t+2) z
  common : ∀ i x j y:ZMod p, Same t z i x j y

theorem Window.split (G:Window p n t z) (i:ZMod p) {S:Finset (ZMod p)}
    (D:∀x∈S,∀y∈S,Same (t+2) z i x i y) :
    Band (t+1) z i S (face (t+2) z i) ∧ Set.InjOn (face (t+2) z i) ↑S := by
  refine ⟨fun x X y Y=>(D x X y Y).hits,?_⟩
  intro u U v V E
  exact Classical.byContradiction fun N=>separate G.short N (D v V u U) E

theorem Window.varied (G:Window p n t z) (i:ZMod p) : Active (face t z i) := by
  by_contra K
  have E (x y:ZMod p):face t z i y=face t z i x:=Classical.byContradiction fun N=>K ⟨_,_,N⟩
  have D (x y:ZMod p):Same (t+1) z i x i y:=(G.common _ _ _ _).succ (E x y)
  have B:Band t z i univ (face (t+1) z i) := fun x _ y _=>(D x y).hits
  have V:Active (face (t+1) z i) := by
    by_contra M
    obtain ⟨L,I⟩:=G.split i (S:=univ) (fun u _ v _=>(D u v).succ
      (Classical.byContradiction fun N=>M ⟨_,_,N⟩))
    exact L.even G.good G.odd (fun _ _ F=>I (mem_univ _) (mem_univ _) F)
  have P (j y:ZMod p) : face t z j y=face t z i 0 := by
    by_cases J:j=i
    · subst j;exact E _ _
    by_contra U
    let r:ZMod p:=(face t z j y-face t z i 0)/(j-i)
    have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U) (sub_ne_zero.mpr J)
    obtain ⟨x,w,W,F⟩:=B.varies G.good V R
    apply exclusive G.good R J W _ F (y:=y)
    apply (G.common _ _ _ _).along
    rw [E 0 x]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr J)).symm
  have U (j y k w:ZMod p):Same (t+1) z j y k w:=
    (G.common _ _ _ _).succ ((P k w).trans (P j y).symm)
  let F:=fun j:ZMod p=>face (t+1) z j 0
  have I:Function.Injective F:=by
    intro j k J
    exact Classical.byContradiction fun N=>separated G.short N (U k 0 j 0) J
  have C (x:ZMod p):face (t+1) z i x=F i:=by
    obtain ⟨j,J⟩:=Finite.injective_iff_surjective.mp I (face (t+1) z i x)
    have M:j=i:=Classical.byContradiction fun N=>separated G.short N (U i x j 0) J
    exact J.symm.trans (congrArg F M)
  obtain ⟨x,y,T⟩:=V
  exact T ((C x).trans (C y).symm)

end Torus.Chain.Panel

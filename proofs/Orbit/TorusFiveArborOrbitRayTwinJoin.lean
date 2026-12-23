import TorusFiveArborOrbitRayTwinLeaf
namespace Torus.Near.Trit.Twin
open Digits Duplex Finset Ovals
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ} {I J:Type}
local notation "F" => ZMod 3


theorem combine (s g:Fin 3→ℕ)
    (H:∀i:Fin 3,Panel b (s i) (g i)):
    Panel (b+1) (∑i,s i) (∑i,g i):=by
  choose z x e w B using H
  let f (i:Σu:Fin 3,Fin (g u)):=enclose i.1 (z i.1 i.2)
  let r (i:Σu:Fin 3,Fin (g u)):Σu:Fin 3,Fin (s u):=⟨i.1,w i.1 i.2⟩
  let l (i:Σu:Fin 3,Fin (g u)):=x i.1 i.2
  let h (i:Σu:Fin 3,Fin (g u)):=e i.1 i.2
  refine panel (f:=f) (s:=l) (e:=h) (w:=r) ?_ (by simp) (by simp)
  have W:∀i j:Σu:Fin 3,Fin (g u),i≠j→ r i=r j→((f i).1:F)=((f j).1:F)→
      l i≠l j ∧ h i=h j:=by
    rintro ⟨i,X⟩ ⟨j,Y⟩ A D E
    have Q:i=j:=congrArg Sigma.fst D
    subst j
    simp [r] at D
    exact (B i).1 X Y (fun V=>A (by rw [V])) D E
  refine ⟨W,?_⟩
  rintro ⟨i,X⟩ ⟨j,Y⟩ ⟨k,Z⟩ A D E U P Q R
  have K:i=j:=congrArg Sigma.fst U
  subst j
  by_cases L:i=k
  · subst k
    simp [r,h,l,May] at P Q R U
    have G:=(B i).2 X Y Z (fun V=>A (by rw [V])) (fun V=>D (by rw [V])) (fun V=>E (by rw [V]))
      U (by simpa [May] using P) (by simpa [May] using Q) (by simpa [May] using R)
    constructor
    · simpa [f,r,enclose] using G.1
    intro T
    rcases G.1 with S|⟨_,S⟩
    · exact G.2 (peel (i:=i) (k:=i) (C:=z i Z) S T).2
    exact G.2 (flat (peel (i:=i) (k:=i) (C:=z i X) S (flat T).rotate.line).2).rotate.rotate.line
  have O:((z i X).1:F)≠((z i Y).1:F):=by
    intro HF
    have M:=W _ _ A U HF
    exact L (congrArg Sigma.fst (Prod.mk.inj (P M.1 (Prod.ext U M.2))).1)
  exact ⟨Or.inl O,fun T=>L (peel (i:=i) (k:=k) (C:=z k Z) O T).1⟩

end Torus.Near.Trit.Twin

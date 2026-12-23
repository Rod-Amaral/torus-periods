import TorusFiveInkKit
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

variable {l m:Fin t} {P Q R:Site} {W:Kit t d a b}

theorem Kit.bridge (L:Flat 2 (2^(a+2):ℕ) (W.west l P) (W.west l Q) (W.west m R))
    (ne:P.1≠Q.1) (same:W.base l P=W.base l Q) :
    W.base l P=W.base m R ∧
    (top d l P%2=top d l Q%2 → top d l P%2=top d m R%2) ∧
    (top d l P=top d l Q → top d l P=top d m R) := by
  unfold Kit.west at L
  rw [←same] at L
  have E:=code Nat.prime_two (by omega) L ne
  rw [←E] at L
  exact ⟨E,bits L ne (small _ _ _) (small _ _ _)⟩

theorem Kit.held (L:Flat 2 (2^(a+2):ℕ) (W.west l P) (W.west l Q) (W.west m R))
    (ne:P.1≠Q.1) (same:special d l P ↔ special d l Q) :
    l=m ∧ (special d l P ↔ special d m R) := by
  have e:W.base l P=W.base l Q:=by
    apply Fin.ext
    unfold Kit.base
    split_ifs <;> simp <;> tauto
  obtain ⟨E,_,F⟩:=Kit.bridge L ne e
  have G:=congrArg Fin.val E
  simp only [Kit.base,top] at G F
  rw [Fin.ext_iff]
  have C : special d l P → l.val<d := And.left
  have D : special d m R → m.val<d := And.left
  split_ifs at G F <;> simp only at G <;> first | omega | grind

theorem Kit.allowed (L:Flat 2 (2^(a+2):ℕ) (W.west l P) (W.west l Q) (W.west l R))
    (h:l.val<d) : cond P Q R := by
  intro ne
  constructor
  · intro p q
    have H:=Kit.held L ne (by simp [special,p,q])
    simpa [special,p,h] using H.2
  intro p q
  have H:=Kit.held L ne (by simp [special,p,q,h])
  have r:R.2≠0:=by simpa [special,p,h] using H.2
  have E:W.base l P=W.base l Q:=by
    apply Fin.ext
    simp [Kit.base,special,p,q,h]
  have A:=(Kit.bridge L ne E).2
  exact ⟨r,by simpa [top,special,p,q,r,h] using A⟩

#print axioms Kit.allowed

end Torus.Duplex.Gem

import TorusFiveArborBuffer
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem Early.limit (H0:Early z B C)
    (H:∀i:K,hits z h i p 2=9) (X:Wing.strip z h p 2 1≤9) (Y:Wing.strip z h p 2 2≤9)
    (F:9≤farther z h p 1 1 ∨ 9≤farther z h p 1 2):
    (∀i:K,hits z h i p 3=9) ∨ ∀i:K,hits z h i p 3=6 ∧
      0<outside z h i p 1 1 ∧ 0<outside z h i p 1 2:=by
  have L (i:K):Listed (counts z h p 2 i):=
    choices H0.site.state (Nat.zero_le B) (first_blocks H0.site.ok.lip h i p) (H i)
  have D (i u:K) (E:0<counts z h p 2 i u) (r:K) (N:r≠0):
      farther z h p 1 r+3*beam (counts z h p 2) i u r≤27:=by
    have V:ActiveAt z h i (augment p 2 u) 1:=(active _ _ _ _ 1).mpr E
    rw [←at_digit z h i p 1 u r]
    exact (Nat.le_add_right _ _).trans ((creditAt H0.site.state (by have:=H0.high;omega) V r (.inl N)).trans (low_fund _ _ _ _ _))
  have U:Scarce (counts z h p 2):=by
    refine ⟨?_,by rwa [total_strip],by rwa [total_strip]⟩
    rcases F with F|F
    · left
      intro i u E
      have:=D i u E 1 (by decide)
      have:=D i u E 2 (by decide)
      omega
    right
    intro i u E
    have:=D i u E 1 (by decide)
    have:=D i u E 2 (by decide)
    omega
  have T:=panel_rule L U
  rcases T with T|T
  · left;simpa only [counts,zero_tag] using T
  right
  intro i
  obtain ⟨A,B,C⟩:=T i
  have P:=at_digit z h i p 1 0 1
  have Q:=at_digit z h i p 1 0 2
  simp [augment] at P Q
  exact ⟨by simpa only [counts,zero_tag] using A,by omega,by omega⟩

theorem Early.six (H0:Early z B C) (W0:blocks (arr z h i p 1)) (P:hits z h i p 3=6)
    (Q:0<outside z h i p 1 1 ∧ 0<outside z h i p 1 2):
    ∃u:K,tag z h i p 3 u=6:=by
  have W:=canPay H0.site.state h i p (show 1≤B by have:=H0.high;omega)
  have U:space (arr z h i p 1) 2 2:=by
    intro j u H
    have:=W j u H
    have:=low_fund z C p 1 1
    have:=low_fund z C p 1 2
    unfold roomAt at *
    omega
  have V:span (arr z h i p 1)=tag z h i p 3:=funext (col_count z h i p 1)
  have L:=census z h i p 1
  norm_num at L
  rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide,P,←V] at L
  obtain ⟨a,b,c,E⟩:=block_code W0 (line_size z h i p 1)
  rw [←V]
  rw [E] at U L ⊢
  exact six_case a b c L U

#print axioms Early.limit
#print axioms Early.six

end Torus.Pencil.Fuse.Arbor

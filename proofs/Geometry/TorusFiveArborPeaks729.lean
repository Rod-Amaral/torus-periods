import TorusFiveArborPeaksAll
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

theorem width729 (H:Feasible 3 6 14 z):
    6≤(good 3 5 14 z).card ∧
    (∀i≤5,∀j≤5,i≠j → Strong 3 5 i z ∨ Strong 3 5 j z) ∧
    (∀i<5,Weak 3 5 i z → Maximal 3 5 (i+1) z) ∧
    (∀i≤5,Weak 3 5 i z → Weak 3 5 6 z → Packed 3 5 7 z):=by
  refine ⟨peak_count (a:=5) (by decide) H,?_,?_,?_⟩
  · intro l L j J N
    exact doubles (a:=5) (by decide) (by decide) H N L J
  · intro l L J
    exact successor (a:=5) (by decide) (by decide) H J L
  intro l L J W
  exact twoEnd (a:=5) (by decide) H L J W

theorem levelThree (H:Feasible 3 6 14 z) (L:Weak 3 5 3 z):
    ∃u<27,∃w,Feasible 3 3 7 w ∧
      (∀x<27,∀y<27,z (u+27*y)-z (u+27*x)=2187*(w y-w x)) ∧
      ∀s:ZMod 3,∃x<27,27≤load 6 7 s z (u+27*x):=by
  obtain ⟨m,w,Y⟩:=group (p:=3) (a:=5) (D:=3) (S:={3}) (k:=3) (by decide) H
    (by simpa using L) (by simp) (by simp) (by simp) (by decide)
  have A:m=7:=by have:=Y.cost;omega
  subst m
  obtain ⟨u,hu,G⟩:=Y.data
  have I:Within 3 2 4 3 z w u:=⟨hu,G⟩
  refine ⟨u,hu,w,Y.graph,G,?_⟩
  intro s
  obtain ⟨x,hx,L⟩:=Torus.Chain.width27_top Y.graph s
  exact ⟨x,hx,(Nat.le_mul_of_pos_right _ L).trans (I.lower s 3 hx)⟩

#print axioms width729
#print axioms levelThree

end Peaks

end Depth

end Torus.Pencil.Arbor

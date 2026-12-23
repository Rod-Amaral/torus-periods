import TorusFiveArborOrderPair
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
theorem width729 (H:Feasible 3 6 14 z):
    (∃g,Allocation 3 6 14 z g) ∧
    (∀d≤2,∃J,Peak 3 6 J d z) ∧
    (∀d≤5,∀e≤5,d≠e → (∃J,Peak 3 6 J d z) ∨ ∃J,Peak 3 6 J e z) ∧
    (∀d<5,Miss 3 5 d z → Maximal 3 5 (d+1) z) ∧
    (∀d≤5,Miss 3 5 d z → Miss 3 5 6 z → Packed 3 5 7 z):=by
  refine ⟨assign (a:=5) (by decide) H,?_,?_,?_,?_⟩
  · intro d hd
    apply everyLevel (a:=5) H (by omega)
    have:=Torus.Pencil.Fuse.Arbor.ternaryLower (A:=5+1-d) (by omega)
    omega
  · intro d hd e he ne
    exact doubles (a:=5) (by decide) (by decide) H ne hd he
  · intro d hd L
    exact fullSuccessor (a:=5) (by decide) (by decide) H L hd
  intro d hd L W
  exact twoEnd (a:=5) (by decide) H hd L W

theorem charges729 (H:Feasible 3 6 14 z) (P:Peak 3 6 J d z) {R:ZMod 3} (N:R≠0):
    ∃x<729,243+3^max J (5-d)≤2*slice 6 d J R z x ∧ slice 6 d J R z x≤243:=by
  obtain ⟨x,hx,L⟩:=P.locate N
  refine ⟨x,hx,?_,le_trans slice_le (load_any (a:=5) H.free hx N)⟩
  exact sliceRound (a:=5) (by decide) H.lip (by have:=P.1;omega) L

theorem levelThree (H:Feasible 3 6 14 z) (L:Miss 3 5 3 z):
    ∃u<27,∃w,Feasible 3 3 7 w ∧
      (∀x<27,∀y<27,z (u+27*y)-z (u+27*x)=2187*(w y-w x)) ∧
      ∀s:ZMod 3,∃x<27,27≤load 6 7 s z (u+27*x):=by
  obtain ⟨m,w,Y⟩:=Miss.strip (by decide:2<3 ∨ 3+1+5≤14) H L (by decide)
  have A:m=7:=by have:=Y.cost;omega
  subst m
  obtain ⟨u,hu,G⟩:=Y.data
  have I:Within 3 2 4 3 z w u:=⟨hu,G⟩
  refine ⟨u,hu,w,Y.graph,G,?_⟩
  intro s
  obtain ⟨x,hx,L⟩:=Torus.Chain.width27_top Y.graph s
  exact ⟨x,hx,(Nat.le_mul_of_pos_right _ L).trans (I.lower s 3 hx)⟩



#print axioms width729
#print axioms charges729
#print axioms levelThree

end Orders

end Depth

end Torus.Pencil.Arbor

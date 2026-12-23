import TorusFiveArborOrderNodes
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

theorem eachClass (odd:2<p) (H:Feasible p (a+1) n z) (U:u<p^a):
    ∃d,d+(a+1)<n ∧ (∀x<p,∀y<p,(p:ℤ)^(a+d) ∣ z (u+p^a*y)-z (u+p^a*x)) ∧
      Clear p a d a z u ∧
      ∀s:ZMod p,s≠0 → ∃x<p,slice (a+1) d a s z (u+p^a*x)=p^a:=by
  obtain ⟨d,D,P⟩:=nodeExists odd H (le_refl a) U
  exact ⟨d,D,P.final odd H⟩

theorem classes729 (H:Feasible 3 6 14 z):
    ∀u<243,∃d<8,(∀x<3,∀y<3,(3:ℤ)^(5+d) ∣ z (u+243*y)-z (u+243*x)) ∧
      Clear 3 5 d 5 z u ∧
      ∀s:ZMod 3,s≠0 → ∃x<3,slice 6 d 5 s z (u+243*x)=243:=by
  intro u U
  obtain ⟨d,D,K⟩:=eachClass (a:=5) (by decide) H U
  exact ⟨d,by omega,K⟩

#print axioms eachClass
#print axioms classes729

end Orders

end Depth

end Torus.Pencil.Arbor

import TorusFiveArborGlobeClosed
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}

theorem combined (H:Feasible 3 3 (b+4) z) (E:Account 3 3 b 2 z C)
    (Q:¬Quiet 3 3 z) (B:3≤b):
    C 0 1 1+C 0 1 2≤14 ∧ b≠3:=by
  obtain ⟨_,X,Y⟩:=Torus.Pencil.Arbor.Depth.BranchRay.Early.low H E Q B
  obtain ⟨_,A,L⟩:=first H E Q B
  have U:=padding H.lip E
  have K:=row_two U X Y B
  choose S P G using classify H E Q B
  by_contra! R
  apply excluded (M:=panel z C 1) (p:=C 0 2 1) (q:=C 0 2 2) _ (funext G) P
  refine ⟨low_cap E (by omega) one_ne_zero,low_cap E (by omega) (by decide:(2:F)≠0),
    low_cap E (by omega) one_ne_zero,low_cap E (by omega) (by decide:(2:F)≠0),
    by omega,K,?_⟩
  by_cases J:b=3
  · subst b
    exact .inr (row_final U)
  left
  omega

theorem front (B:3≤b):Tip.Front b:=by
  intro V C H E Q
  obtain ⟨P,X,Y⟩:=first H E Q B
  exact ⟨P,X,Y,(combined H E Q B).1⟩

theorem no_seven : Tip.NoSeven:=by
  intro V C H E
  have Q:¬Quiet 3 3 V:=by
    apply minimum_active (by decide:0<3) (index_high 3 (by decide:1<3))
    rw [Trio.three_cost]
    exact H
  exact (combined (b:=3) H E Q (by decide)).2 rfl

end Torus.Pencil.Arbor.Depth.Globe

import TorusFiveArborReserveTipRound
namespace Torus.Pencil.Arbor.Depth.Tip
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens
open Torus.Pencil.Arbor.Depth.Reserve
variable {o h₀ j₀:ZMod 3}

theorem quiet_account {C:Policy 3} (H:Feasible 3 3 8 z) (E:Account 3 3 4 2 z C)
    (Q:Quiet 3 3 z):
    Account 3 3 3 2 (Torus.Tree.cut 3 3 z) (fun x d r=>C (x%27) (d+1) r):=by
  refine ⟨?_,?_,?_⟩
  · intro d x y D r
    have X:x%27<3^3:=Nat.mod_lt _ (by decide)
    have Y:y%27<3^3:=Nat.mod_lt _ (by decide)
    have J:(3:ℤ)^d∣Torus.Tree.cut 3 3 z (y%27)-Torus.Tree.cut 3 3 z (x%27):=by
      change (3:ℤ)^d∣Torus.Tree.cut 3 3 z (y%3^3)-Torus.Tree.cut 3 3 z (x%3^3)
      simpa only [Torus.Tree.cut,Nat.mod_mod,Nat.cast_ofNat] using D
    apply E.local_eq
    rw [cut_diff H.lip Q X Y,pow_succ']
    exact mul_dvd_mul_left _ J
  · intro x X d r W
    rw [Nat.mod_eq_of_lt (show x<27 from X),←shift_load H.lip Q d r X]
    apply E.valid X
    obtain ⟨L,N⟩:=allowed_iff.mp W
    exact allowed_iff.mpr ⟨by omega,N.imp_right (by omega)⟩
  intro x X
  rw [Nat.mod_eq_of_lt (show x<27 from X)]
  let F₁:ℕ×F→ℕ×F:=fun w=>(w.1+1,w.2)
  have J:Function.Injective F₁:=by
    rintro ⟨a,r⟩ ⟨c,s⟩ P
    simpa [F₁] using P
  have B:(Torus.Tree.Allowed 3 4).image F₁⊆Torus.Tree.Allowed 3 5:=by
    intro w W
    obtain ⟨⟨d,r⟩,Y,rfl⟩:=mem_image.mp W
    obtain ⟨L,N⟩:=allowed_iff.mp Y
    exact allowed_iff.mpr ⟨by dsimp [F₁];omega,N.imp_right (by dsimp [F₁];omega)⟩
  have K:=sum_le_sum_of_subset (f:=fun w:ℕ×F=>C x w.1 w.2) B
  rw [sum_image J.injOn] at K
  exact K.trans (E.total X)

theorem heavy_aux (U:Front 4) (D:NoSeven)
    (H:Feasible 3 6 14 z) (T:Tint 3 6 2 z f) (G:378≤groupSize 3 6 f A)
    (Q:135≤groupSize 3 5 (f ∘ put i) A) (J:54≤groupSize 3 4 (f ∘ put i ∘ put l) A)
    (K:Gain 5 3 (child z i) (f ∘ put i) A)
    (S:Solid 3 3 (f ∘ put i ∘ put l ∘ put o) A) (X:x<27):
    TipRound z i l o x ∧ ∀y<27,(3:ℤ)^4∣tip z i l o y-tip z i l o x:=by
  have W:Feasible 3 3 11 (tip z i l o):=((H.restrict i).restrict l).restrict o
  obtain ⟨V,Z,N⟩:=tip_normal W ((K.down l).down o) S
  have E:=grant_account H N T G Q J K S
  exact rounded H N U Z E (fun q=>D (Z.cut q) (quiet_account Z E q)) X

end Torus.Pencil.Arbor.Depth.Tip

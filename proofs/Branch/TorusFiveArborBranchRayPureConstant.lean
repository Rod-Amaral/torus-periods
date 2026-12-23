import TorusFiveArborBranchRayPureBeam
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}

theorem quiet_one (H:Feasible 3 m (n+1) z) (P:Prefix 3 m (m+1) z):
    ∀x<3^m,load m 1 (1:F) z x=0:=by
  have K:Quiet 3 m z:=quiet_prefix H.lip (fun x X y Y=>
    (pow_dvd_pow _ (Nat.le_succ m)).trans (P x X y Y))
  have J:Prefix 3 m m (Torus.Tree.cut 3 m z):=by
    intro x X y Y
    have :=P x X y Y
    rw [pow_succ',cut_diff H.lip K X Y] at this
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp this
  intro x X
  rw [shift_load H.lip K 0 1 X]
  exact quiet_prefix (H.cut K).lip J x X 1 (mem_units.mpr one_ne_zero)

theorem silent_nine (H:Feasible 3 2 10 z) (S:Silent 3 1 6 z):False:=by
  have E:Solid 3 2 (fun _:ℕ=>(0:F)) 0:=fun _ _=>rfl
  have G:Gain 2 6 z (fun _:ℕ=>(0:F)) 0:=by
    refine ⟨?_,fun i=>⟨?_,fun _=>trivial⟩⟩
    · exact fun x X _ y Y _=>S.decide_more (by decide) H 0 x X y Y (by simp)
    exact fun x X _ y Y _=>(S.down H.lip i).decide_more (by decide) (H.restrict i) 0 x X y Y
      (by simp)
  obtain ⟨x,X,_,P⟩:=Reserve.start (k:=1) (b:=1) H G E
  have K:=Reserve.upper H (b:=1) (D:=6) rfl X
  norm_num [penalty] at P K
  omega

theorem unequal (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B) (D:Shape z i U₀ V E₀):U₀≠V:=by
  intro F₁
  subst V
  have H:=G.good.restrict i
  have T:=g_tint G S
  have K:Solid 3 2 (tint 3 3 z ∘ put i) U₀:=by
    intro y Y
    obtain ⟨j,w,W,rfl⟩:=breakdown Y
    have L:=D.value j (w:F)
    simpa [dot,pos,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using W:w<3)] using L
  have P:Prefix 3 2 3 (child z i):=
    fun x X y Y=>(T.diff X Y).mp ((K _ X).trans (K _ Y).symm)
  have Z:Quiet 3 2 (child z i):=quiet_prefix H.lip
    (fun x X y Y=>(pow_dvd_pow _ (by decide:2≤3)).trans (P _ X _ Y))
  have O:=G.opened.step G.good G.tint (i:=i) ⟨l,N,x,X,fun E=>G.ne (E.symm.trans C)⟩
  apply silent_nine H
  apply spareChain H
  intro d U
  rcases (show d=0 ∨ d=1 ∨ 1<d by omega) with rfl|rfl|L
  · refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [Z x X _ (mem_units.mpr one_ne_zero)];decide
  · refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [quiet_one H P _ X];decide
  exact (O _ L U).fill S
end Torus.Pencil.Arbor.Depth.BranchRay.Pure

import TorusFiveArborBranchRayPureSlot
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
variable {I₀ J₀ L₀:ℤ}

theorem unique_points (G:Node 2 z f A B) (X:x<27) (Y:y<27) (W:w<27)
    (Q:(q:F)≠0) (N:x≠w) (L:y≠w)
    (P:fits 3 3 2 q ((x:ℤ)-w) (z x-z w)) (T:fits 3 3 2 q ((y:ℤ)-w) (z y-z w)):x=y:=by
  have K:=Torus.Pencil.unique (d:=2) G.good.free W Q
  rw [←card_filter] at K
  apply card_le_one.mp K
  · exact mem_filter.mpr ⟨mem_range.mpr X,N.symm,P⟩
  exact mem_filter.mpr ⟨mem_range.mpr Y,L.symm,T⟩

theorem joined (P:fits 3 3 2 q ((x:ℤ)-w) (z x-z w))
    (T:fits 3 3 2 q ((y:ℤ)-x) (z y-z x)):fits 3 3 2 q ((y:ℤ)-w) (z y-z w):=by
  simpa only [fits,←mul_add,sub_add_sub_cancel] using Int.ModEq.add T P

theorem virtual (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (Q:(q:F)≠0) (W:U₀-V=(q:F)*(h-e))
    (P:fits 3 3 2 q ((lone i E₀ e:ℤ)-put l x) (z (lone i E₀ e)-z (put l x))):
    fits 3 3 2 q ((lone i E₀ h:ℤ)-lone i E₀ e) (z (main i E₀)-z (lone i E₀ e)):=by
  obtain ⟨k,K⟩:=liftSlot Q (hop G S D W)
  rw [show (pos i h 0:ℤ)-lone i E₀ e+3^2*k.val=(pos i h k:ℤ)-lone i E₀ e by
      simp only [pos_add,show (0:F).val=0 by decide,Nat.cast_zero];ring] at K
  by_cases L:k=E₀ h
  · subst k;exact K
  have Y:fits 3 3 2 q ((pos i h k:ℤ)-lone i E₀ e) (z (pos i h k)-z (lone i E₀ e)):=by
    apply Int.ModEq.trans _ K
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    rw [←neg_sub]
    exact dvd_neg.mpr (D.cong G S J L)
  have Z (j t:F):pos i j t≠put l x:=by
    intro E
    apply N
    simpa [pos,put_cast] using congrArg (fun y:ℕ=>(y:F)) E.symm
  have E:=unique_points G (pos_lt i h k) (pos_lt i e (E₀ e)) (put_lt (a:=2) l X) Q
    (Z h k) (Z e (E₀ e)) (joined P Y) P
  obtain ⟨rfl,rfl⟩:=(pos_eq _ _ _ _ _).mp E
  exact (L rfl).elim
end Torus.Pencil.Arbor.Depth.BranchRay.Pure

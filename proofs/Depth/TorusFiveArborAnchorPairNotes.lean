import TorusFiveArborAnchorPairIntro
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.AnchorPair
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t m j q r e : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
variable {c s t₀ r₀ e₀ L R C D G V W X Y Z : F}
open Torus.Chain.Canopy Torus.Chain.Canopy.Last
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Orders
variable {α β γ ξ η δ : F}

variable {u v w : Place}

def Across (u v:Place) (j:ℕ) (s:F) : Prop :=
  (j=0 ∧ s=v.row-u.row ∧ v.row≠u.row) ∨
  (j=1 ∧ s=v.part-u.part ∧ v.part≠u.part ∧ v.row=u.row) ∨
  (j=2 ∧ s=v.tile-u.tile ∧ v.tile≠u.tile ∧ v.part=u.part ∧ v.row=u.row)

theorem Across.ne (P:Across u v j s) : s≠0 := by
  rcases P with ⟨_,rfl,N⟩|⟨_,rfl,N,_⟩|⟨_,rfl,N,_,_⟩ <;>exact sub_ne_zero.mpr N

theorem Across.lt (P:Across u v j s) : j<3 := by
  unfold Across at P
  rcases P with Q|Q|Q <;>omega

theorem Across.shift (P:Across u v j s) (x y:ℕ) :
    Shift 3 j (u.atX x) (v.atX y) s := by
  unfold Place.atX
  rcases P with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,H⟩|⟨rfl,rfl,_,K,H⟩
  · exact Shift.put_diff _ _ _ _
  · rw [H]
    exact (Shift.put_diff _ _ _ _).put_same _
  rw [H,K]
  exact ((Shift.put_diff _ _ _ _).put_same _).put_same _

theorem Place.expand (u:Place) (H:Lip 3 z) (x y:ℕ) :
    z (u.atX y)-z (u.atX x)=(3:ℤ)^3*(u.below z y-u.below z x) := by
  unfold Place.atX Place.below
  rw [dy H,dy (Lip.sub H _),dy (Lip.sub (Lip.sub H _) _)]
  ring

theorem Pair.within (T:Pair z i l) (U:u.row=i) (V:v.row=i) (P:x<27) (Q:y<27) :
    (3:ℤ)^3∣z (v.atX y)-z (u.atX x) := by
  have E:=T.eq _ (put_lt u.part (put_lt u.tile (show x<3^3 from P))) 0 (by decide)
  have D:=T.eq _ (put_lt v.part (put_lt v.tile (show y<3^3 from Q))) 0 (by decide)
  unfold Place.atX
  rw [U,V]
  have W₀:=dvd_sub E D
  rw [sub_sub_sub_cancel_left] at W₀
  exact W₀

theorem Pair.between (T:Pair z i l) (U:u.row=i) (V:v.row=l) (P:x<27) (Q:y<27) :
    (3:ℤ)^3∣z (v.atX y)-z (u.atX x) := by
  unfold Place.atX
  rw [U,V]
  exact T.eq _ (put_lt _ (put_lt _ (show x<3^3 from P)))
    _ (put_lt _ (put_lt _ (show y<3^3 from Q)))

end

end Torus.Pencil.Arbor.Depth.AnchorPair

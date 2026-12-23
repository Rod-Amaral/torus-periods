import TorusFiveArborDensityPrice
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

def outside (a:ℕ) (f:ℕ→F) (i A ρ:F):ℕ:=
  ∑l∈univ.erase i,groupSize p a (f ∘ put l) (A+ρ*(l-i))

theorem below (T:Tint p (a+1) d z f) (X:x<p^a) (C:f (put i x)=A) (ρ:F):
    outside a f i A ρ≤cross a d ρ z i x:=by
  unfold outside cross
  rw [←sum_erase_add _ _ (mem_univ i)]
  apply le_trans _ (Nat.le_add_right _ _)
  apply sum_le_sum
  intro l L
  have E:=(mem_erase.mp L).1
  rw [sum_boole,Nat.cast_id]
  apply Finset.card_le_card
  intro y Y
  obtain ⟨W,N⟩:=mem_filter.mp Y
  have J:f (put l y)=A+ρ*(l-i):=N
  exact mem_filter.mpr ⟨W,E,(Sector.aim T (mem_range.mp W) X J C
    (by rw [add_sub_cancel_left]) (Ne.symm E)).2⟩

theorem member (N:l≠i) (Q:B-A=ρ*(l-i)) (f:ℕ→F) (a:ℕ):
    groupSize p a (f ∘ put l) B≤outside a f i A ρ:=by
  unfold outside
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨N,mem_univ _⟩))
  rw [←Q,add_sub_cancel]

theorem trit (T:Tint p (a+1) (d+1) z f) (H:Lip p z) (i A:F):
    Settled p a (d+1) (f ∘ put i) A:=by
  intro x X y Y V C
  have W:=((T.down H i).diff X Y).mpr ((H.sub i) V)
  exact W.symm.trans C

end Torus.Pencil.Arbor.Depth.Density

import TorusFiveArborSliceBoundGate
namespace Torus.Pencil.Arbor.Depth.SliceBound
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.Density
variable {c t₀:ℤ}

theorem price_at (H:Feasible p (a+1) n z) (X:x<p^a)
    (C:mark z d ρ c (put i x)=0) (R:ρ≠0):
    (∑j∈univ.erase i,groupSize p a (mark z d ρ c ∘ put j) 0)+
      p*load a d ρ (child z i) x≤p^a:=by
  have K:=load_any (d:=d) H.free (put_lt i X) R
  rw [load_step H.lip] at K
  refine le_trans (Nat.add_le_add_right ?_ _) K
  unfold cross
  rw [←sum_erase_add _ _ (mem_univ i)]
  apply le_trans _ (Nat.le_add_right _ _)
  apply sum_le_sum
  intro l L
  rw [sum_boole,Nat.cast_id]
  apply Finset.card_le_card
  intro y Y
  obtain ⟨W,N⟩:=mem_filter.mp Y
  exact mem_filter.mpr ⟨W,(mem_erase.mp L).1,same C N⟩

theorem estimate (O:2<p) (J:0<a) (H:Feasible p (a+1+b+1) (n+1) z)
    (K:n≤heightIndex p (a+1)+d+b)
    (V:DecidedBy p (a+1+b+1) (b+2) (d+1) z) (R:ρ≠0) (c:ℤ):
    (p+1)*groupSize p (a+1+b+1) (mark z d ρ c) 0 ≤ 2*p^(a+1+b+1):=by
  rw [count,pow_succ',←mul_assoc]
  apply envelope O _ (fun i=>basic _ _ _)
  · intro i U
    obtain ⟨x,X⟩:=card_pos.mp U
    obtain ⟨X,C⟩:=mem_filter.mp X
    have D:=price_at H (mem_range.mp X) (i:=i) (c:=c) (d:=d) C R
    rw [←add_sum_erase _ _ (mem_univ i)]
    exact Nat.add_le_add_left ((Nat.le_add_right _ _).trans D) _
  intro i U
  apply price J (H.restrict i) K (share H.lip i ρ c _ _) (closed V i ρ c) R U
  intro x X C
  exact price_at H X C R

end Torus.Pencil.Arbor.Depth.SliceBound

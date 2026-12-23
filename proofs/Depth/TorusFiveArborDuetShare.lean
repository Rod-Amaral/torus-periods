import TorusFiveArborDuetLength
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth

open Torus.Chain.Canopy
theorem high_tile (a t:ℕ) (z:ℕ→ℤ):
    high (t+1+(a+1)) t (t+1) z≤(eligible 3 t (t+1+(a+1)) z).card*3^(a+1):=by
  let R:=eligible 3 t (t+1+(a+1)) z
  have K:R⊆range (3^(t+1)):=filter_subset _ _
  rw [←tiles.card (by decide:0<3) K]
  apply card_le_card
  intro x X
  obtain ⟨L,V⟩:=mem_filter.mp X
  rw [tiles.mem]
  refine ⟨mem_range.mp L,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))),?_⟩⟩
  have M:x%3^(t+1)≡x [MOD 3^(t+1)]:=same_residue _
  exact fun _ W Z=>V _ W (M.symm.trans Z)

theorem high_share (H:Feasible 3 (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (Q:2*(a+1)+c≤heightIndex 3 (a+1))
    (T:Tint 3 (t+1+(a+1)) t z f) (G:Binary (t+1+(a+1)) f A B) (V:A≠B):
    (2*t+5)*high (t+1+(a+1)) t (t+1) z≤2*(5+2*c)*3^(t+1+(a+1)):=by
  let R:=eligible 3 t (t+1+(a+1)) z
  have K:R⊆range (3^(t+1)):=filter_subset _ _
  have X (u) (W:u∈R):u<3^(t+1+(a+1)):=
    (mem_range.mp (K W)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let C:Finset (ZMod 3):={A,B}
  have side (u) (W:u∈R):f u∈C:=by simpa only [C,mem_insert,mem_singleton] using G u (X u W)
  have bound (u:ZMod 3): (2*t+5)*(R.filter (fun x=>f x=u)).card≤(5+2*c)*3^(t+1):=by
    let W:=R.filter (fun x=>f x=u)
    have J:W⊆R:=filter_subset _ _
    have G:Together 3 (t+1) z W:=by
      intro x I y L
      exact (T.diff (X _ (J I)) (X _ (J L))).mp
        ((mem_filter.mp I).2.trans (mem_filter.mp L).2.symm)
    have Z:=tight (by decide) H Q (J.trans K)
      (fun _ I=>(mem_filter.mp (J I)).2) G le_rfl
    rwa [Nat.sub_self,pow_zero,one_mul,show 3+(t+1)*(3-1)=2*t+5 by omega,
      show 3+2+c*(3-1)=5+2*c by omega] at Z
  have e:C.card=2:=by simp [C,V]
  have Z:=sum_le_sum (s:=C) (fun u _=>bound u)
  rw [←mul_sum,←card_eq_sum_card_fiberwise side,sum_const,e,smul_eq_mul,←mul_assoc] at Z
  apply (Nat.mul_le_mul_left _ (high_tile a t z)).trans
  rw [←mul_assoc,pow_add 3 (t+1) (a+1),←mul_assoc (2*(5+2*c))]
  exact Nat.mul_le_mul_right _ Z

end Torus.Pencil.Arbor.Depth.Duet

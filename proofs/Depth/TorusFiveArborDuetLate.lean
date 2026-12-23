import TorusFiveArborFifthLater
import TorusFiveArborDuetWall
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth

noncomputable def late (m b D:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  ∑ w∈Torus.Tree.Allowed 3 (b+1),load m (w.1+D) w.2 z x

theorem late_limit (H:Feasible 3 (a+1) n z) (J:n=a+1+(b+D+1)) (X:x<3^(a+1)):
    late (a+1) b D z x≤(2*(b+1)+1)*3^a:=by
  unfold late
  have K (w:ℕ×F) (W:w∈Torus.Tree.Allowed 3 (b+1)):load (a+1) (w.1+D) w.2 z x≤3^a:=by
    obtain ⟨d,r⟩:=w
    obtain ⟨L,S⟩:=allowed_iff.mp W
    rcases S with N|N
    · exact load_any H.free X N
    exact top_limit H.free (by omega) X _
  apply (sum_le_sum K).trans
  rw [sum_const,allowed_size (Nat.succ_pos b),smul_eq_mul,show (b+1)*(3-1)+1=2*(b+1)+1 by omega]

theorem late_step (L:Lip 3 z):
    late (m+1) b D z (put i x)=laterSum b m D z i x+3*late m b D (child z i) x:=by
  unfold late laterSum
  simp_rw [load_step L]
  rw [sum_add_distrib,←mul_sum]

theorem late_ge (L:Lip 3 z) (i:F) (m x b D:ℕ):
    3*late m b D (child z i) x ≤ late (m+1) b D z (put i x):=by
  rw [late_step L]
  exact Nat.le_add_left _ _

theorem cover_one (b m:ℕ) (P:∀l:F,l≠i→∀w<3^m, (3:ℤ)^D∣z (put l w)-z (put i x) ∨
    (3:ℤ)^D∣z (put l w)-z (put i y)):
    2*3^m≤laterSum b m D z i x+laterSum b m D z i y:=by
  have E (u:ℕ):laterSum b m D z i u=
      ∑l:F,∑w∈range (3^m),future b z i l u w D:=by
    unfold laterSum future cross
    rw [sum_comm]
    exact sum_congr rfl fun _ _=>sum_comm
  rw [E,E,←sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod 3))))
  have K:2*3^m=∑_∈univ.erase i,3^m:=by simp [card_erase_of_mem,ZMod.card]
  rw [K]
  apply sum_le_sum
  intro l L
  rw [←sum_add_distrib]
  have J:3^m=∑_∈range (3^m),1:=by simp
  apply J.le.trans
  apply sum_le_sum
  intro w W
  rcases P _ (mem_erase.mp L).1 w (mem_range.mp W) with R|R
  · exact (future_pos (mem_erase.mp L).1 (Int.modEq_iff_dvd.mpr R)).trans (Nat.le_add_right _ _)
  exact (future_pos (mem_erase.mp L).1 (Int.modEq_iff_dvd.mpr R)).trans (Nat.le_add_left _ _)

theorem cover (L:Lip 3 z) (P:PartialPrefix 3 (m+1) D z f A) (Q:PartialPrefix 3 (m+1) D z f B)
    (G:Binary (m+1) f A B)
    (X:x<3^m) (Y:y<3^m) (I:f (put i x)=A) (J:f (put i y)=B) (b:ℕ):
    2*3^m+3*(late m b D (child z i) x+late m b D (child z i) y)≤
      late (m+1) b D z (put i x)+late (m+1) b D z (put i y):=by
  have E:2*3^m≤laterSum b m D z i x+laterSum b m D z i y:=by
    apply cover_one
    intro l _ w W
    rcases G _ (put_lt l W) with C|C
    · exact .inl (P _ (put_lt i X) I _ (put_lt l W) C)
    exact .inr (Q _ (put_lt i Y) J _ (put_lt l W) C)
  rw [late_step L,late_step L]
  omega
end Torus.Pencil.Arbor.Depth.Duet

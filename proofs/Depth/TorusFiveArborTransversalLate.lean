import TorusFiveArborTransversalHole
namespace Torus.Pencil.Arbor.Depth.Transversal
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
open Torus.Shear

theorem late_hole (P:2<p) (H:Free p (a+1) (p^n) z) (J:n≤a+1+(b+D+1))
    (X:x<p^(a+1)):
    ∃y<p^(a+1),(p:ℤ)^D∣z y-z x ∧
      ∑w∈Torus.Tree.Allowed p (b+1),load (a+1) (w.1+D) w.2 z y <
        ((b+1)*(p-1)+1)*p^a:=by
  obtain ⟨y,Y,E,V⟩:=hole P H J X
  refine ⟨y,Y,E,?_⟩
  have K (w:ℕ×ZMod p) (W:w∈Torus.Tree.Allowed p (b+1)):
      load (a+1) (w.1+D) w.2 z y≤p^a:=by
    obtain ⟨d,r⟩:=w
    obtain ⟨L,S⟩:=allowed_iff.mp W
    rcases S with N|N
    · exact load_any H Y N
    exact top_limit H (by omega) Y _
  rw [←allowed_size (p:=p) (Nat.succ_pos b),←smul_eq_mul,←sum_const]
  apply sum_lt_sum K
  unfold Full at V
  simp only [Nat.add_sub_cancel] at V
  push Not at V
  exact V

theorem late_strict (H:Feasible 3 (a+1) n z) (J:n≤a+1+(b+D+1))
    (X:x<3^(a+1)):
    ∃y<3^(a+1),(3:ℤ)^D∣z y-z x ∧ Duet.late (a+1) b D z y <
      (2*(b+1)+1)*3^a:=by
  obtain ⟨y,Y,E,L⟩:=late_hole (by decide:2<3) H.free J X
  rw [show (b+1)*(3-1)+1=2*(b+1)+1 by omega] at L
  exact ⟨y,Y,E,L⟩
end Torus.Pencil.Arbor.Depth.Transversal

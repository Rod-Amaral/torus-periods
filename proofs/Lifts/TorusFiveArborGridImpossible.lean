import TorusFiveArborGridLine
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

open Torus.Compression.Sums

theorem rounded_impossible (U:3^m<a) (V:3^m<b) (W:3^m<c):
    ¬Rounded 3 (m+1) a b c:=by
  rintro ⟨d,D,P⟩
  have B {w:ℕ} (X:3^m<w):3^(m-d)≤(w-1)/3^d:=by
    rw [Nat.le_div_iff_mul_le (by positivity),←pow_add,Nat.sub_add_cancel (by omega:d≤m)]
    omega
  rw [show m+1-d=m-d+1 by omega,pow_succ'] at P
  have:=B U
  have:=B V
  have:=B W
  omega

theorem Board.impossible (H:Board m z) (P:0<m):False:=by
  obtain ⟨a,r,U⟩:=H.heavy P
  have V (i:ZMod 3):3^m<(lineCell m z a r i).card:=by rw [row_size];exact U i
  have G (i:ZMod 3):0<(lineCell m z a r i).card:=lt_trans (by positivity) (V i)
  apply rounded_impossible (V 0) (V 1) (V 2)
  apply (Build.exact_sizes (by decide:2<3) (G _) (G _) (G _)).mp
  exact ⟨ℕ,_,_,_,_,_,_,_,_,_,H.clear a r,row_fixed m z a r 0,row_fixed m z a r 1,
    row_fixed m z a r 2,row_sub _ _ _ _ _,row_sub _ _ _ _ _,row_sub _ _ _ _ _,
    rfl,rfl,rfl,by decide,by decide,by decide⟩

theorem no_seven (H:Feasible 3 6 14 z):¬Prefix 3 6 7 z:=by
  intro K
  have Q:Quiet 3 6 z:=quiet_prefix H.lip
    (fun _ X _ Y=>(pow_dvd_pow _ (by decide:6≤7)).trans (K _ X _ Y))
  let w:=Torus.Tree.cut 3 6 z
  have L:Feasible 3 6 13 w:=H.cut Q
  have B:Prefix 3 6 6 w:=by
    intro x X y Y
    have D:=K x X y Y
    rw [show 7=6+1 by decide,pow_succ',cut_diff H.lip Q X Y] at D
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp D
  have R:=quiet_prefix L.lip B
  have M:Prefix 3 6 5 (Torus.Tree.cut 3 6 w):=by
    intro x X y Y
    have D:=B x X y Y
    rw [show 6=5+1 by decide,pow_succ',cut_diff L.lip R X Y] at D
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp D
  exact Board.impossible (m:=4) ⟨L.cut R,M⟩ (by decide)

end Grid

end Three

end Last

end Torus.Chain.Canopy

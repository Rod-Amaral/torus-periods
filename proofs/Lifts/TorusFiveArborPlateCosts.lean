import TorusFiveArborGridAll
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

def reduced (G:ι→ℤ) (i:ι):ℤ:=G i/3
def residue (F:ι→ℤ) (i:ι):ZMod 3:=F i
def depth (F:ι→ℤ) (i:ι):ZMod 9:=F i
def cost (F G:ι→ℤ) (u v:ι):ℕ:=long 3 2 (spot F G u) (spot F G v)
def group (E:Finset ι) (G:ι→ℤ) (a:ZMod 3):Finset ι:=E.filter fun i=>residue G i=a

theorem mem_group : i∈group E G α ↔ i∈E ∧ residue G i=α:=mem_filter

theorem residue_eq : residue F i=residue F j ↔ (3:ℤ)∣F j-F i:=by
  simp only [residue,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,Nat.cast_ofNat]

theorem depth_eq : depth F i=depth F j ↔ (9:ℤ)∣F j-F i:=by
  simp only [depth,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,Nat.cast_ofNat]

theorem shallow (D:depth F i=depth F j):residue F i=residue F j:=
  residue_eq.mpr ((by decide:(3:ℤ)∣9).trans (depth_eq.mp D))

theorem reduced_eq (D:residue G i=residue G j):
    G j-G i=3*(reduced G j-reduced G i):=by
  have K:G i%3=G j%3:=Int.modEq_iff_dvd.mpr (residue_eq.mp D)
  unfold reduced
  linear_combination -K - Int.emod_add_mul_ediv (G j) 3 + Int.emod_add_mul_ediv (G i) 3

theorem cost_one (G:ι→ℤ) (N:residue F i≠residue F j):cost F G i j=1:=by
  have V:¬(3:ℤ)^(0+1)∣F j-F i:=by simpa using mt residue_eq.mpr N
  exact lower (A:=spot F G i) (B:=spot F G j) (by decide:Nat.Prime 3)
    (by decide:0<2) (by simp) (by simp) V

theorem cost_three (U:residue F i=residue F j) (V:residue G i=residue G j)
    (N:depth F i≠depth F j):cost F G i j=3:=by
  exact lower (A:=spot F G i) (B:=spot F G j) (by decide:Nat.Prime 3)
    (by decide:1<2) (by rw [pow_one];exact residue_eq.mp V)
    (by rw [pow_one];exact residue_eq.mp U) (by rw [Nat.cast_ofNat,show (3:ℤ)^(1+1)=9 by decide];exact mt depth_eq.mpr N)

theorem cost_nine (U:depth F i=depth F j) (V:depth G i=depth G j):cost F G i j=9:=by
  have K (x:ℤ):G j-G i≡x*(F j-F i) [ZMOD (3^2:ℕ)]:=by
    rw [Int.modEq_iff_dvd,show ((3^2:ℕ):ℤ)=9 by decide]
    exact dvd_sub (dvd_mul_of_dvd_right (depth_eq.mp U) _) (depth_eq.mp V)
  simp only [cost,long,spot,Torus.Shear.hits,K,↓reduceIte,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one]
  decide

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan

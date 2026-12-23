import TorusFiveArborSectorHeight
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

theorem shifted (X:x<p^(a+1)) (Y:y<p^(a+1)) (N:y≠x) (w:ℤ):
    hits (p^(a+1)) (w-(p:ℤ)^a) ((y:ℤ)-x) = hits (p^(a+1)) w ((y:ℤ)-x):=by
  let v:ℤ:=(y:ℤ)-x
  obtain ⟨e,Q,E⟩:=(Nat.dvd_prime_pow (prime p)).mp
    (Int.ofNat_dvd.mp (Int.gcd_dvd_right v (p^(a+1):ℕ)))
  have L:e≤a:=by
    by_contra! R
    have B:((p^(a+1):ℕ):ℤ)∣(y:ℤ)-x:=
      (Int.ofNat_dvd.mpr ((pow_dvd_pow _ R).trans (dvd_of_eq E.symm))).trans
        (Int.gcd_dvd_left _ _)
    exact N ((Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr B)).eq_of_lt_of_lt X Y).symm
  have P:=Nat.pow_pos (prime p).pos (n:=a+1)
  have D:((v.gcd (p^(a+1):ℕ)):ℤ)∣(p:ℤ)^a:=by
    rw [E,Nat.cast_pow];exact pow_dvd_pow _ L
  unfold v at D
  simp only [hits_eq P,dvd_sub_left D]

theorem shift_total (S:U⊆range (p^(a+1))) (X:x∈U) (g:ℕ→ℤ):
    ∑ y∈U,hits (p^(a+1)) (g y-g x) ((y:ℤ)-x) =
      (∑ y∈U,hits (p^(a+1)) (g y-g x-(p:ℤ)^a) ((y:ℤ)-x)) + p^(a+1):=by
  have P:=Nat.pow_pos (prime p).pos (n:=a+1)
  have N:¬((p^(a+1):ℕ):ℤ)∣-(p:ℤ)^a:=by
    rw [dvd_neg,←Nat.cast_pow,Int.ofNat_dvd]
    exact fun W=> (Nat.pow_lt_pow_right (prime p).one_lt (Nat.lt_succ_self a)).not_ge
      (Nat.le_of_dvd (Nat.pow_pos (prime p).pos) W)
  rw [←sum_erase_add _ _ X,←sum_erase_add _ (fun y=>hits (p^(a+1))
    (g y-g x-(p:ℤ)^a) ((y:ℤ)-x)) X,sub_self,sub_self,zero_sub,hits_self P,hits_self P,
    ite_eq_left (dvd_zero _),ite_eq_right N,add_zero]
  congr 1
  apply sum_congr rfl
  intro y Y
  exact (shifted (mem_range.mp (S X)) (mem_range.mp (S (mem_erase.mp Y).2))
    (mem_erase.mp Y).1 _).symm
end Torus.Pencil.Arbor.Depth.Transversal

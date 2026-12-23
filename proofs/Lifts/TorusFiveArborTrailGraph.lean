import TorusFiveArborTrailRate
import TorusFiveArborCanopyAll
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan


def low (p d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℤ:=z x/(p:ℤ)^d

theorem Together.low_eq (B:Together p d z S) (X:x∈S) (Y:y∈S) :
    z y-z x=(p:ℤ)^d*(low p d z y-low p d z x) := by
  obtain ⟨u,Q⟩:=B x X y Y
  have P:z y=z x+(p:ℤ)^d*u:=by linear_combination Q
  have R: (p:ℤ)^d≠0:=pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [low,low,P,Int.add_mul_ediv_left _ _ R,add_sub_cancel_left,add_sub_cancel_left]

theorem Together.clear (B:Together p d z S) (H:Feasible p m n z)
    (L:S⊆range (p^m)) : Clear p m (low p d z) (fun u:ℕ=>(u:ℤ)) S := by
  intro i I j J k K E D N t c U V W
  let f:=low p d z
  have X (u:ℕ) (A:On p m f (fun u:ℕ=>(u:ℤ)) u t c) :
      (u:ℤ)-i≡(f u-f i)*t [ZMOD (p^m:ℕ)]:=by
    rw [Int.natCast_pow,mul_comm, mul_sub]
    simpa only [add_sub_add_right_eq_sub] using A.sub U
  have Y (u:ℕ) (A:u∈S) :
      (p:ℤ)*z u-p*z i≡(f u-f i)*(p:ℤ)^(d+1) [ZMOD (p^n:ℕ)]:=by
    rw [←mul_sub,B.low_eq I A,pow_succ',mul_comm (f u-f i),mul_assoc]
  exact H.free _ (mem_range.mp (L I)) _ (mem_range.mp (L J)) _ (mem_range.mp (L K))
    E D N ⟨_,_,_,_,X _ V,Y _ J,X _ W,Y _ K⟩

theorem Together.follows (B:Together p d z S) (Q:Safe p m d z S) :
    Follows p m (low p d z) (fun u:ℕ=>(u:ℤ)) S := by
  intro i I j J l R V
  change (p:ℤ)^l∣(j:ℤ)-i
  by_contra W
  obtain ⟨k,K,U⟩:=order_below W
  apply Q i I j J k (by omega) U
  rw [B.low_eq I J,show k+d+1=d+(k+1) by omega,pow_add]
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ (show k+1≤l by omega)).trans V)

theorem toll (H:Feasible p m n z) (L:S⊆range (p^m)) (Q:Safe p m d z S)
    (K:Together p d z S) (B:t<S.card) : S.card-1+bill p m t≤p^m :=
  (K.clear H L).toll (prime p) (K.follows Q) B

theorem density (H:Feasible p m n z) (L:S⊆range (p^m)) (Q:Safe p m d z S)
    (K:Together p d z S) (B:j≤m) : (p+j*(p-1))*S.card≤p*(p^m+p^j) :=
  (K.clear H L).density (prime p) (K.follows Q) B

end Torus.Chain.Canopy

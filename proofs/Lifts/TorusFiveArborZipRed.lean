import TorusFiveArborZipBlue
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

namespace Interleave
open Torus.Digits Torus.Compression.Pivot
variable {X Y Z U V:ℤ} {c h r u v w:ℕ} {P Q R:Point}

variable {s f g:ℕ}

def Red (p h x y u r t s:ℕ):Prop:=
  Line p (p^(2*h+2)) (red p h x r) (red p h y t) (red p h u s)

theorem crimson (I:i<2*h+1) (E:Exact 2 i ((y:ℤ)-x)):
    Exact p i ((red p h y t).2-(red p h x r).2):=by
  have B:=write_order (p:=p) (by decide:0<1) E I
  rw [one_mul] at B
  simp only [red,add_sub_add_comm,←mul_sub]
  exact preserve B (dvd_mul_of_dvd_left (pow_dvd_pow _ I) _)

theorem deeper (I:i≤2*h+1) (E:(2:ℤ)^i∣(y:ℤ)-x):
    (p:ℤ)^i∣(red p h y t).2-(red p h x r).2:=by
  by_cases V:(2:ℤ)^(2*h+1)∣(y:ℤ)-x
  · simp only [red,write_same V,add_sub_add_left_eq_sub,←mul_sub]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ I) _
  obtain ⟨j,J,U⟩:=order (p:=2) V
  have L:i≤j:=le_of_not_gt fun D=>U.2 ((pow_dvd_pow _ D).trans E)
  exact (pow_dvd_pow _ L).trans (crimson J U).1

theorem red_pair (G:Red p h x y u r t s) (R:r<p) (T:t<p)
    (I:i<2*h+1) (E:(2:ℤ)^(i+1)∣(y:ℤ)-x) (Q:Exact 2 i ((u:ℤ)-x)):
    r=t:=by
  by_contra N
  have V:Line (p^1) (p^(2*h+2)) (red p h x r) (red p h y t) (red p h u s):=by
    rw [pow_one]
    exact G
  apply (crimson (p:=p) (r:=r) (t:=s) I Q).2
  exact strike (k:=i+1) (l:=0) V (by decide:0<1) (by decide) (by omega)
    (by omega) (by omega) (apart R T N) (deeper I E) (by simp)

theorem red_three (G:Red p h x y u r t s) (R:r<p) (T:t<p) (S:s<p)
    (V:(2:ℤ)^(2*h+1)∣(y:ℤ)-x) (W:(2:ℤ)^(2*h+1)∣(u:ℤ)-x):
    r=t ∨ t=s ∨ s=r:=by
  have D:=Rows.Sample.determinant G ((p:ℤ)^(2*h+2))
  simp only [Int.natCast_pow,red,write_same V,write_same W,add_sub_add_left_eq_sub,←mul_sub] at D
  have L (Y:ℤ):(p:ℤ)^(2*h+2)∣p*(p^(2*h+1)*Y):=by
    rw [←mul_assoc,←pow_succ']
    exact dvd_mul_right _ _
  have B:=D (dvd_mul_left _ _) (dvd_mul_right _ _) (dvd_mul_right _ _) (L _) (L _)
  have E:(p:ℤ)^(2*h+2)∣p^(2*h+1)*(((t:ℤ)-r)*(s-r)*(s-t)):=by
    convert B using 1
    ring
  rw [pow_succ,Int.mul_dvd_mul_iff_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at E
  have P:=Nat.prime_iff_prime_int.mp (prime p)
  by_contra! N
  have M (x y:ℕ) (X:x<p) (Y:y<p) (U:x≠y):¬(p:ℤ)∣(y:ℤ)-x:=by simpa using (apart X Y U).2
  exact (not_or.mpr ⟨fun K=>not_or.mpr ⟨M _ _ R T N.1,M _ _ R S N.2.2.symm⟩
    (P.dvd_or_dvd K),M _ _ T S N.2.1⟩) (P.dvd_or_dvd E)

end Interleave

end Torus.Chain.Canopy

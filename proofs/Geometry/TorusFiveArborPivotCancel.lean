import TorusFiveArborGroupGap
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

theorem remove (E:Exact p h X) (L:(p:ℤ)^(a+h) ∣ Y*X):
    (p:ℤ)^a ∣ Y:=by
  obtain ⟨u,Q,N⟩:=Orders.leading E
  have K:¬(p:ℤ)∣u:=fun B=>N ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr B)
  rw [Q,pow_add,mul_comm _ (u),←mul_assoc,mul_comm ((p:ℤ)^a),mul_comm _ ((p:ℤ)^h),
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at L
  rw [mul_comm] at L
  exact (Nat.prime_iff_prime_int.mp (prime p)).pow_dvd_of_dvd_mul_left _ K L

theorem ratio (E:Exact p h X) (L:(p:ℤ)^h∣Y) (n:ℕ):
    ∃W:ℤ,Y≡W*X [ZMOD (p:ℤ)^n]:=by
  obtain ⟨u,Q,N⟩:=Orders.leading E
  obtain ⟨v,B⟩:=Pencil.inverse (p:=p) (t:=u)
    (fun K=>N ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr K)) n
  obtain ⟨y,rfl⟩:=L
  refine ⟨v*y,?_⟩
  rw [Q]
  convert (B.mul_left ((p:ℤ)^h*y)).symm using 1 <;>ring

theorem cancel (J:(p:ℤ)^j₀∣R*U) (E:Exact p h (R*V)) (L:h≤j₀+D)
    (M:(p:ℤ)^(a+D)∣Z*V):(p:ℤ)^a∣Z*U:=by
  apply remove E
  rw [show Z*U*(R*V)=Z*V*(R*U) by ring]
  apply dvd_trans (pow_dvd_pow _ (show a+h≤a+D+j₀ by omega))
  rw [pow_add _ (a+D)]
  exact mul_dvd_mul M J

#print axioms cancel
#print axioms ratio

end Pivot

end Torus.Compression

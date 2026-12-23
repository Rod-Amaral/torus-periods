import TorusFiveArborChainOrder
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

theorem adjacent (L:Lip p w) (H:Short p a d z) (ab:k≤b+1)
    (hx:x<p^(a+k)) (hy:y<p^(a+k)) (ne:x≠y)
    (xy:x%p^a=y%p^a) (xz:x%p^a≠l%p^a):
    ¬Flat ((p:ℤ)^(a+k)) ((p:ℤ)^(a+d+b))
      (pair p (join p a d z w) x) (pair p (join p a d z w) y) (pair p (join p a d z w) l):=by
  obtain ⟨j,J,R,T⟩:=far H xz w
  rintro ⟨X,Y,Z,W,hX,hY,hZ,hW,e⟩
  have B:(p:ℤ)^j∣Z:=(hZ.of_dvd (pow_dvd_pow _ (by omega:j≤a+k))).dvd_iff.mpr R
  have C:¬(p:ℤ)^(j+d)∣W:=mt (hW.of_dvd (pow_dvd_pow _ (by omega:j+d≤a+d+b))).dvd_iff.mp T
  have all (i:ℕ) (ai:a≤ i) (ik:i≤a+k):(p:ℤ)^i∣X:=by
    induction i,ai using Nat.le_induction with
    | base=>exact (hX.of_dvd (pow_dvd_pow _ ik)).dvd_iff.mpr (mod_nat.mpr xy)
    | succ i A ih=>
      have dx:=ih (by omega)
      have bound:i+d≤a+d+b:=by omega
      have dy:(p:ℤ)^(i+d)∣Y:=
        (hY.of_dvd (pow_dvd_pow _ bound)).dvd_iff.mpr
          (deep d L A ((hX.of_dvd (pow_dvd_pow _ (by omega:i≤a+k))).dvd_iff.mp dx))
      have prod:(p:ℤ)^i*(p:ℤ)^(j+d)∣X*W:=by
        rw [e,←pow_add,show i+(j+d)=i+d+j by omega,pow_add _ (i+d)]
        exact mul_dvd_mul dy B
      obtain ⟨q,hq⟩:=dx
      rw [hq,mul_assoc ((p:ℤ)^i) q] at prod
      have u:=Int.dvd_of_mul_dvd_mul_left
        (pow_ne_zero i (Int.natCast_ne_zero.mpr (prime p).ne_zero)) prod
      have dq:(p:ℤ)∣q:=by
        have pr:=Nat.prime_iff_prime_int.mp (prime p)
        by_contra hn
        exact C (pr.pow_dvd_of_dvd_mul_left _ hn u)
      rw [hq,pow_succ]
      exact mul_dvd_mul_left _ dq
  exact ne ((mod_nat.mp (hX.dvd_iff.mp (all _ (by omega) le_rfl))).eq_of_lt_of_lt hx hy)

#print axioms adjacent

end Chain

end Torus

import TorusFiveArborDivideLast
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

omit [Fact p.Prime] in
theorem Deep.prefix (E:Deep p a m d z) (hx:x<p^m):
    z x ≡ z (x%p^a) [ZMOD (p:ℤ)^(a+d)]:=by
  apply Int.modEq_iff_dvd.mpr
  apply E x hx _ ((Nat.mod_le _ _).trans_lt hx) a le_rfl
  exact Int.modEq_iff_dvd.mp (firstInput p a x)

theorem apart (H:Short p a d z) (Q:x%p^a≠y%p^a) (E:Deep p a m d z) (hx:x<p^m) (hy:y<p^m):
    ∃j<a,(p:ℤ)^j∣(y:ℤ)-x ∧ ¬(p:ℤ)^(j+d)∣z y-z x:=by
  have J {i:ℕ} (le:i≤a): (p:ℤ)^i∣(y:ℤ)-x ↔ (p:ℤ)^i∣(↑(y%p^a):ℤ)-↑(x%p^a):=
    (((firstInput p a y).sub (firstInput p a x)).of_dvd (pow_dvd_pow _ le)).dvd_iff
  obtain ⟨j,A,B⟩:=order_below (show ¬(p:ℤ)^a∣(y:ℤ)-x from fun E=>Q (mod_nat.mp E))
  have L:=Nat.pow_pos (prime p).pos (n:=a)
  have T:=H _ (Nat.mod_lt x L) _ (Nat.mod_lt y L) j A ⟨(J A.le).mp B.1,mt (J A).mpr B.2⟩
  refine ⟨j,A,B.1,fun E₀=>T ?_⟩
  exact (((E.prefix hy).sub (E.prefix hx)).of_dvd
    (pow_dvd_pow _ (by omega:j+d≤a+d))).dvd_iff.mp E₀


theorem distinctPrefix (L:Deep p a (a+k) d z) (H:Short p a d z) (ab:k≤b+1)
    (hx:x<p^(a+k)) (hy:y<p^(a+k)) (hl:l<p^(a+k)) (ne:x≠y)
    (xy:x%p^a=y%p^a) (xz:x%p^a≠l%p^a):
    ¬Flat ((p:ℤ)^(a+k)) ((p:ℤ)^(a+d+b))
      (pair p z x) (pair p z y) (pair p z l):=by
  obtain ⟨j,J,R,T⟩:=apart H xz L hx hl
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
          (L _ hx _ hy i A ((hX.of_dvd (pow_dvd_pow _ (by omega:i≤a+k))).dvd_iff.mp dx))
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



#print axioms distinctPrefix

end Divide

end Chain

end Torus

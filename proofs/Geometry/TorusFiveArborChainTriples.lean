import TorusFiveArborChainAdjacent
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

theorem triples (H:Feasible p a (a+d+1) z) (S:Short p a (d+1) z)
    (tail:Feasible p k (b+1) w) (ab:k≤b+1)
    (hx:x<p^(a+k)) (hy:y<p^(a+k)) (hz:l<p^(a+k)) (nxy:x≠y) (nxz:x≠l) (nyz:y≠l):
    ¬Flat ((p:ℤ)^(a+k)) ((p:ℤ)^(a+d+1+b))
      (pair p (join p a (d+1) z w) x) (pair p (join p a (d+1) z w) y)
        (pair p (join p a (d+1) z w) l):=by
  intro h
  by_cases xy:x%p^a=y%p^a
  · by_cases xz:x%p^a=l%p^a
    · have lt (u:ℕ) (hu:u<p^(a+k)):u/p^a<p^k:=
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (prime p).pos)).mpr (by rwa [mul_comm,←pow_add])
      have ne {u v:ℕ} (hm:u%p^a=v%p^a) (hn:u≠v):u/p^a≠v/p^a:=by
        intro eq
        apply hn
        have T:=Nat.mod_add_div u (p^a)
        rw [hm,eq,Nat.mod_add_div] at T
        exact T.symm
      apply tail.plain (lt _ hx) (lt _ hy) (lt _ hz) (ne xy nxy) (ne xz nxz)
        (ne (xy.symm.trans xz) nyz)
      rw [pow_add _ a k,pow_add _ (a+d+1) b] at h
      exact shrink (pow_ne_zero a (Int.natCast_ne_zero.mpr (prime p).ne_zero))
        (pow_ne_zero (a+d+1) (Int.natCast_ne_zero.mpr (prime p).ne_zero)) h
        (suffix xy) (strip xy) (suffix xz) (strip xz)
    exact adjacent tail.lip S ab hx hy nxy xy xz h
  by_cases xz:x%p^a=l%p^a
  · exact adjacent tail.lip S ab hx hz nxz xz xy h.swap
  by_cases yz:y%p^a=l%p^a
  · exact adjacent tail.lip S ab hy hz nyz yz (Ne.symm xy) h.rotate
  have P:=Nat.pow_pos (prime p).pos (n:=a)
  apply H.plain (Nat.mod_lt x P) (Nat.mod_lt y P) (Nat.mod_lt l P) xy xz yz
  obtain ⟨X,Y,Z,W,A,B,C,D,E⟩:=h
  have R (u:ℕ):join p a (d+1) z w u ≡ z (u%p^a) [ZMOD (p:ℤ)^(a+d)]:=
    (leading u).of_dvd (pow_dvd_pow _ (by omega))
  have J:=pow_dvd_pow (p:ℤ) (by omega:a≤a+k)
  have K:=pow_dvd_pow (p:ℤ) (by omega:a+d≤a+d+1+b)
  exact ⟨X,Y,Z,W,(A.of_dvd J).trans ((firstInput p a y).sub (firstInput p a x)),
    (B.of_dvd K).trans ((R y).sub (R x)),(C.of_dvd J).trans ((firstInput p a l).sub (firstInput p a x)),
    (D.of_dvd K).trans ((R l).sub (R x)),E⟩

#print axioms triples

end Chain

end Torus

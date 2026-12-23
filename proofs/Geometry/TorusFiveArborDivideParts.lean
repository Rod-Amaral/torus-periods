import TorusFiveArborDivideApart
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

def Parts (p a k D h:ℕ) (z:ℕ→ℤ):Prop:=
  ∀u<p^a,∃w,Feasible p k h w ∧
    ∀x<p^k,∀y<p^k,z (u+p^a*y)-z (u+p^a*x)=(p:ℤ)^(D+a)*(w y-w x)

theorem checkThree (H:Feasible p a (a+d+1) z) (S:Short p a (d+1) z)
    (E:Deep p a (a+k) (d+1) z) (W:Parts p a k (d+1) (b+1) z) (ab:k≤b+1)
    (hx:x<p^(a+k)) (hy:y<p^(a+k)) (hz:l<p^(a+k)) (nxy:x≠y) (nxz:x≠l) (nyz:y≠l):
    ¬Flat ((p:ℤ)^(a+k)) ((p:ℤ)^(a+d+1+b))
      (pair p z x) (pair p z y)
        (pair p z l):=by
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
      obtain ⟨w,T,Z⟩:=W (x%p^a) (Nat.mod_lt x (Nat.pow_pos (prime p).pos))
      have K {v:ℕ} (hv:v<p^(a+k)) (R:x%p^a=v%p^a):
          z v-z x=(p:ℤ)^(a+d+1)*(w (v/p^a)-w (x/p^a)):=by
        have G:=Z _ (lt _ hx) _ (lt _ hv)
        rw [show d+1+a=a+d+1 by omega,Nat.mod_add_div x,R,Nat.mod_add_div v] at G
        exact G
      apply T.plain (lt _ hx) (lt _ hy) (lt _ hz) (ne xy nxy) (ne xz nxz)
        (ne (xy.symm.trans xz) nyz)
      rw [pow_add _ a k,pow_add _ (a+d+1) b] at h
      exact shrink (pow_ne_zero a (Int.natCast_ne_zero.mpr (prime p).ne_zero))
        (pow_ne_zero (a+d+1) (Int.natCast_ne_zero.mpr (prime p).ne_zero)) h
        (suffix xy) (K hy xy) (suffix xz) (K hz xz)
    exact distinctPrefix E S ab hx hy hz nxy xy xz h
  by_cases xz:x%p^a=l%p^a
  · exact distinctPrefix E S ab hx hz hy nxz xz xy h.swap
  by_cases yz:y%p^a=l%p^a
  · exact distinctPrefix E S ab hy hz hx nyz yz (Ne.symm xy) h.rotate
  have P:=Nat.pow_pos (prime p).pos (n:=a)
  apply H.plain (Nat.mod_lt x P) (Nat.mod_lt y P) (Nat.mod_lt l P) xy xz yz
  obtain ⟨X,Y,Z,W,A,B,C,D,Q⟩:=h
  have R (u:ℕ) (hu:u<p^(a+k)):z u ≡ z (u%p^a) [ZMOD (p:ℤ)^(a+d)]:=
    (E.prefix hu).of_dvd (pow_dvd_pow _ (by omega))
  have J:=pow_dvd_pow (p:ℤ) (by omega:a≤a+k)
  have K:=pow_dvd_pow (p:ℤ) (by omega:a+d≤a+d+1+b)
  exact ⟨X,Y,Z,W,(A.of_dvd J).trans ((firstInput p a y).sub (firstInput p a x)),
    (B.of_dvd K).trans ((R y hy).sub (R x hx)),(C.of_dvd J).trans ((firstInput p a l).sub (firstInput p a x)),
    (D.of_dvd K).trans ((R l hz).sub (R x hx)),Q⟩


#print axioms checkThree

end Divide

end Chain

end Torus

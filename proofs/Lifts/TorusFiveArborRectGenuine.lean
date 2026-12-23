import TorusFiveArborRectAll
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

open Genuine

theorem restore (hm:0<m) (A:Within m d) (B:Thin m d):Restores m d:=by
  intro ι f n hn H V J
  exact repair_all hm B (by rwa [mul_comm _ 2]) (Crossing.secure hm A B.pair _ _ _ hn H V J)

theorem all_widths (hm:0<m) (A:Within m d) (B:Thin m d):
    Restores m d ∧ Secure m d ∧ (Partitions m d ↔ m.primeFactors.card≤2):=by
  have K:=restore hm A B
  refine ⟨K,K.secure hm,?_,K.partitions hm⟩
  intro E
  have T:Within m 0:=by
    intro p P a L r G X
    exact (A p P a L r G X).imp_right (fun H=>lt_of_le_of_lt (Nat.zero_le _) H)
  have S:Sparse m 0:=fun _ _ hp _ _ _ Q _=>False.elim (hp.pos.not_ge Q)
  apply (Genuine.general hm T S).2.2.mp
  intro ι f n hn H V J
  exact E _ _ _ hn H V (by omega)

theorem triple (hp:p.Prime) (hq:q.Prime) (hr:r.Prime)
    (C:(p^a).Coprime (q^b*r^k)) (D:(q^b).Coprime (r^k))
    (Q:q≤p) (R:r≤q) (B:d+2<q+r)
    (H:Secure (p^a*(q^b*r^k)) d):
    Restores (p^a*(q^b*r^k)) d:=by
  intro ι f n hn K V W
  have L:=Nat.pow_pos hq.pos (n:=b)
  have Y:=Nat.pow_pos hr.pos (n:=k)
  have X:=Nat.mul_pos L Y
  have F:=Nat.pow_pos hp.pos (n:=a)
  have T:Room (q^b*r^k) (r-1):=by
    intro t ht G
    have I:=hr.pos
    rcases ht.dvd_mul.mp G with Z|Z
    · rw [(Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow Z)]
      omega
    rw [(Nat.prime_dvd_prime_iff_eq ht hr).mp (ht.dvd_of_dvd_pow Z)]
    omega
  have P:=Solved.join L Y D (decompose hq hr (e:=d) (by omega) b k)
  have J:=Solved.extend hp X T hr.pos P (by omega) (by omega) a
  apply completed C F X
  apply J _ (demand_span F X _ _ _) (demand_positive C (H _ _ _ hn K V W))
  rw [demand_mass F X,mul_comm _ 2]
  omega

theorem at4725:Restores 4725 5:=
  triple (p:=7) (q:=5) (r:=3) (a:=1) (b:=2) (k:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) Crossing.width4725

end Rect

end Torus.Projection.Energy.Fill

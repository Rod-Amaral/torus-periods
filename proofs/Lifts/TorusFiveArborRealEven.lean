import TorusFiveArborRealStrong
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

theorem primary_even (hp:p.Prime) (ha:2≤a)
    (J:2*p^a<tau (p^a) (p^b)+edge p a):Even (tau (p^a) (p^b)):=by
  have hm:=Nat.pow_pos hp.pos (n:=a)
  have hn:=Nat.pow_pos hp.pos (n:=b)
  have L:=small_edge hp ha
  have ab:a≤b:=by
    by_contra! h
    have X:=Nat.pow_le_pow_right hp.pos (show b+1≤a by omega)
    rw [pow_succ'] at X
    have Y:=swapBound hm hn
    have R:=Nat.mul_le_mul_right (p^b) hp.two_le
    omega
  obtain ⟨f,H⟩:=tau_spec hm hn
  obtain ⟨k,X,Y⟩:=(at_power hp ha H (V:=univ) (by simpa using J)).doubleBound hp (by omega) ab H
  rw [Fintype.card_fin] at X
  exact ⟨k,by omega⟩

theorem even (hp:p.Prime) (ha:2≤a) (hn:0<n)
    (J:2*p^a<tau (p^a) n+edge p a):Even (tau (p^a) n):=by
  rw [primaryOnly hp a hn] at J ⊢
  exact primary_even hp ha J

theorem true_even (hp:p.Prime) (ha:2≤a) (hn:0<n)
    (H:IsGreatest {k | HasSet (p^a) n k} b) (J:2*p^a<b+edge p a):Even b:=by
  have E:=H.unique (tau_isGreatest (Nat.one_lt_pow (by omega:a≠0) hp.one_lt) hn)
  subst b
  exact even hp ha hn J

theorem even729 (hn:0<n) (H:IsGreatest {k | HasSet 729 n k} b)
    (J:1406<b):Even b:=
  true_even Nat.prime_three (a:=6) (by decide) hn H (by change 1458<b+52;omega)

end Genuine

end Torus.Projection.Energy.Fill

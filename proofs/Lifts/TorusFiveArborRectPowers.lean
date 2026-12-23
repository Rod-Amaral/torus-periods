import TorusFiveArborRectCount
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

open Genuine

theorem sufficient (hp:p.Prime) (hq:q.Prime) (C:(p^a).Coprime (q^b))
    (I:d+2<p+q) (J:p^a*q^b*k≤V.card+d)
    (H:∀u:ℤ→ℤ,Local (p^a*q^b) u → (pick (p^a*q^b) u f V).card≤k):
    FullCount (p^a*q^b) k f V:=by
  have P:=Nat.pow_pos hp.pos (n:=a)
  have Q:=Nat.pow_pos hq.pos (n:=b)
  apply completed C P Q
  apply decompose hp hq (e:=d) (by omega) a b _ (demand_span P Q _ _ _) (demand_positive C H)
  rw [demand_mass P Q]
  omega

theorem criterion (hp:p.Prime) (hq:q.Prime) (C:(p^a).Coprime (q^b))
    (I:d+2<p+q) (J:p^a*q^b*k≤V.card+d):
    FullCount (p^a*q^b) k f V ↔ ∀u:ℤ→ℤ,Local (p^a*q^b) u → (pick (p^a*q^b) u f V).card≤k:=
  ⟨fun T _ L=>T.safe (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)) L,
   sufficient hp hq C I J⟩

theorem powers (hp:p.Prime) (hq:q.Prime) (N:p≠q)
    (ha:0<a) (hb:0<b) (P:p^a=2 ∨ d<edge p a) (Q:q^b=2 ∨ d<edge q b)
    (B:d+2<p+q):
    Restores (p^a*q^b) d ∧ Partitions (p^a*q^b) d:=by
  have A:Restores (p^a*q^b) d:=by
    intro ι f n hn H V J
    have X:=Crossing.mixed hp hq N ha hb P Q (by unfold Crossing.loss;omega)
    apply sufficient hp hq (((Nat.coprime_primes hp hq).mpr N).pow_left a |>.pow_right b) B
    · rwa [mul_comm _ 2]
    exact X _ _ _ hn H V J
  have L:=Nat.pow_pos hp.pos (n:=a)
  have W:=Nat.pow_pos hq.pos (n:=b)
  refine ⟨A,A.partitions (Nat.mul_pos L W) ?_⟩
  rw [Nat.primeFactors_mul L.ne' W.ne',Nat.primeFactors_pow _ ha.ne',Nat.primeFactors_pow _ hb.ne',
    hp.primeFactors,hq.primeFactors]
  exact (card_union_le _ _).trans (by simp)

theorem at675:Restores 675 5 ∧ Partitions 675 5:=
  powers (p:=3) (q:=5) (a:=3) (b:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem at3628411:Restores 3628411 39 ∧ Partitions 3628411 39:=
  powers (p:=19) (q:=23) (a:=3) (b:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Rect

end Torus.Projection.Energy.Fill

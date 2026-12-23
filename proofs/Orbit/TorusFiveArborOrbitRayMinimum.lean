import TorusFiveArborOrbitRayDirectShort
import TorusFiveInkFormula
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

theorem minimum_paint (P:p.Prime) (Q:q.Prime) (odd:2<q) (lt:q<p)
    (low:0<b) (hi:q^b≤p+1):
    q*q^b≤tau (q*p) (q^(b+1)*p):=by
  have B:2≤q^b:=Q.two_le.trans (Nat.le_self_pow low.ne' _)
  have D:=label_capacity (k:=b+1) Q (show 0<1 by decide) B
  rw [pow_one,formula_odd_prime _ Q odd,Nat.factorization_pow_self Q,Nat.clog_pow _ _ Q.one_lt] at D
  obtain ⟨f,J⟩:=D.mpr (by omega)
  have E:Paint q (q^(b+1)) (tau p p) (q*q^b):=by
    obtain ⟨e⟩:Nonempty (Fin (q*q^b) ↪ Fin (q^b)×Fin q):=by
      apply Function.Embedding.nonempty_of_card_le
      simp [mul_comm]
    have V:q^b≤tau p p:=by rw [plane _ P (by omega)];exact hi
    refine ⟨f ∘ e,fun i=>Fin.castLE V (e i).1,?_⟩
    intro i j k ij ik jk L
    obtain ⟨X,Y,Z⟩:=J _ _ _ (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk) L
    exact ⟨fun h=>X (Fin.ext (congrArg (fun y:Fin (tau p p)=>y.val) h)),fun h=>Y (Fin.ext (congrArg (fun y:Fin (tau p p)=>y.val) h)),
      fun h=>Z (Fin.ext (congrArg (fun y:Fin (tau p p)=>y.val) h))⟩
  have C:Nat.Coprime q p:=(Nat.coprime_primes Q P).mpr lt.ne
  have T:=C.mul_right C
  exact E.move Q.pos P.pos P.pos (T.mul_left (T.pow_left _))

theorem small_binary (P:p.Prime) (Q:q.Prime) (odd:2<q) (lt:q<p)
    (H:IsPeriod (2*q*p) l) (low:l.factorization 2≤a) (b:ℕ):
    tau (2*q*p) (2^a*q^(b+1)*p)=2*tau (q*p) (q^(b+1)*p):=by
  have E:q*p*2^1=2*q*p:=by ring
  have Y:Nat.Coprime q 2:=(Nat.coprime_primes Q Nat.prime_two).mpr odd.ne'
  have X:Nat.Coprime p 2:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
  have C:Nat.Coprime (q*p*(q^(b+1)*p)) 2:=(Y.mul_left X).mul_left ((Y.pow_left _).mul_left X)
  have V:0<q*p:=Nat.mul_pos Q.pos P.pos
  have D:=amplifies_of_period Nat.prime_two V (by decide:0<1)
    (C.of_dvd_left (dvd_mul_right _ _)) (by rw [E];omega) (by rw [E];exact H) low
  have h:=D.up Nat.prime_two V (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos) C
    (by rw [E];omega) (le_refl _)
  rwa [E,show q^(b+1)*p*2^a=2^a*q^(b+1)*p by ring,pow_one] at h

end Torus.Duplex.Ridge.Palette

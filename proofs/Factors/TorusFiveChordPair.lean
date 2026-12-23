import TorusFiveChordArbitrary
import TorusFiveCoreFloor
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

theorem own_height (hc:1<c) : c≤firstFull c := by
  have g:=Nat.le_of_dvd (show 0<2*firstFull c by have:=first_pos c;omega)
    (Stack.required (by omega:0<c) (first_pos _) (full_first hc))
  nlinarith

theorem two_large (hc:1<c) (hq:q.Prime) (hp:p.Prime) (lt:q<p)
    (size:65600*(firstFull c)^2≤p) :
    (exactFormula (c*q*p)).factorization p=if 2*(c*q)≤p then 2 else 3 := by
  have le:=own_height hc
  have bound:65600*c^2≤p:=le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left le _)) size
  have big:2*c<p:=by nlinarith
  have cp:c.Coprime p:=(hp.coprime_iff_not_dvd.mpr (fun x=>by
    have := Nat.le_of_dvd (by omega:0<c) x;omega)).symm
  by_cases sm:2*(c*q)≤p
  · rw [ite_eq_left sm]
    let _:Fact p.Prime:=⟨hp⟩
    have co:=cp.mul_left ((Nat.coprime_primes hq hp).mpr lt.ne)
    have w:=Nat.mul_pos (by omega:0<c) hq.pos
    exact le_antisymm (Stack.upper w co (by omega) (j:=0) (by rwa [zero_add,pow_one]))
      (Stack.lower w co (by omega))
  have small:2*c≤q:=by
    by_contra! h
    nlinarith
  have qbig:43≤q:=by
    by_contra! h
    nlinarith
  have cq:c.Coprime q:=(hq.coprime_iff_not_dvd.mpr (fun x=>by
    have := Nat.le_of_dvd (by omega:0<c) x;omega)).symm
  have ord:Ordered [p,q]:=by simp [Ordered,hp,hq,lt,qbig,show 43≤p by omega]
  have z:=last_digit (l:=[q]) hc ord (by simpa using cp.mul_right cq) size
    (by simpa [Spaced] using small) (Or.inl (by simp))
  simpa only [List.prod_cons,List.prod_nil,mul_one,←mul_assoc,mul_right_comm c p q] using z

#print axioms two_large
end
end Torus.Chord

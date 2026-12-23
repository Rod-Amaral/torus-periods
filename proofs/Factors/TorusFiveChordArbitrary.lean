import TorusFiveChordFirst
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

theorem first_basic (hc:1<c) : Base 1 1 c (firstFull c) :=
  ⟨one,by omega,first_pos _,by simp,by simpa using full_first hc⟩

theorem first_dvd_period (hc:1<c) : firstFull c∣period c :=
  first_dvd hc ((setPeriod_iff hc).mpr ⟨period_pos _,fun n hn=>periodic _ n hc hn⟩)

theorem first_co (hc:1<c) (co:c.Coprime d) : (c*firstFull c).Coprime d :=
  co.mul_left ((period_co co).of_dvd_left (first_dvd_period hc))

theorem first_test (hc:1<c) (ord:Ordered l) (co:c.Coprime l.prod)
    (size:∀p∈l,65600*(firstFull c)^2≤p) :
    firstFull (c*l.prod)=firstFull c*l.prod^2 ↔ Spaced c l := by
  have t:=(first_basic hc).test ord (first_co hc co) size
  simp only [one_mul] at t
  have big:=hc.trans_le (Nat.le_mul_of_pos_right _ ord.pos)
  constructor
  · intro eq
    exact t.mp (eq ▸ full_first big)
  intro z
  have pos:=Nat.mul_pos (first_pos c) (Nat.pow_pos ord.pos (n:=2))
  exact le_antisymm ((first_least big).2 ⟨pos,(t.mpr z) ▸ (tau_isGreatest big pos).1⟩)
    (first_square hc ord co)

theorem last_digit (hc:1<c) (ord:Ordered (p::l)) (co:c.Coprime (p::l).prod)
    (size:65600*(firstFull c)^2≤p) (sp:Spaced c l) (room:l≠[] ∨ 2*c≤p^2) :
    (exactFormula (c*(p::l).prod)).factorization p=if 2*(c*l.prod)≤p then 2 else 3 := by
  simpa only [one_mul] using (first_basic hc).digit ord (first_co hc co) size
    (by simpa only [one_mul] using sp) (by simpa only [one_mul] using room)

#print axioms first_test
#print axioms last_digit
end
end Torus.Chord

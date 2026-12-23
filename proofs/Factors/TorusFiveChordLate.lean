import TorusFiveChordPair
import TorusFiveCoreOrder
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

theorem late (hc:0<c) (ord:Ordered (p::l)) (hn:0<n)
    (peak:tau (c*(p::l).prod) n=2*(c*(p::l).prod))
    (low:p<2*(c*l.prod)) :
    ∃ d:ℕ,n=d*(p::l).prod^2 ∧ ((∃q∈l,q≤d) ∨ p<65600*d^2) := by
  have sm:=full_dvd_width ord.pos hn hc (by rw [mul_comm (p::l).prod c];exact peak)
  have f:=one.floor (by simp [Mandatory]) ord
  rw [one_mul,one_mul] at f
  obtain ⟨d,rfl⟩:=f _ hn sm
  refine ⟨d,mul_comm _ _,?_⟩
  have hd:=Nat.pos_of_mul_pos_left hn
  by_contra! h
  obtain ⟨lt,size⟩:=h
  have cn:c^2≤2*d:=by
    have e:=Nat.le_of_dvd (show 0<2*((p::l).prod^2*d) by positivity)
      (Stack.required (Nat.mul_pos hc ord.pos) hn peak)
    rw [mul_pow,mul_comm _ d,←mul_assoc] at e
    exact Nat.le_of_mul_le_mul_right e (Nat.pow_pos ord.pos)
  have clean:(c*d).Coprime (p::l).prod := by
    apply Nat.coprime_of_dvd
    intro q pr dv w
    have qmem:=ord.factor pr w
    have big:43≤q:=(ord.each qmem).2
    have gt:d<q:=by
      rcases List.mem_cons.mp qmem with rfl|e
      · nlinarith
      exact lt q e
    rcases pr.dvd_mul.mp dv with dc|dd
    · have:=Nat.le_of_dvd hc dc
      nlinarith
    exact gt.not_ge (Nat.le_of_dvd hd dd)
  rw [Ordered] at ord
  obtain ⟨hp,big,w,t⟩:=ord
  let _:Fact p.Prime:=⟨hp⟩
  obtain ⟨cp,s⟩:=one.join t hp big w
  simp only [one_mul] at cp s
  rw [List.prod_cons,Nat.coprime_mul_iff_right] at clean
  have R:Frame l.prod (l.prod^2) c d p:=by
    refine ⟨t.pos,Nat.pow_pos t.pos,hc,hd,clean.2.symm.mul_left (clean.2.symm.pow_left 2),?_,s,size⟩
    rw [mul_mul_mul_comm]
    exact cp.mul_left clean.1
  rw [mul_comm _ d,width_cons,height_cons,mul_comm c l.prod,mul_comm d (l.prod^2)] at peak
  have e:=(R.maximum.mp peak).2
  rw [mul_comm l.prod c] at e
  exact low.not_ge e

#print axioms late
end
end Torus.Chord

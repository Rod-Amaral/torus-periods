import TorusFiveChordLate
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

theorem cheaper (hc:1<c) (ord:Ordered l) (co:c.Coprime l.prod) (sp:Spaced c l) :
    firstFull (c*l.prod)=firstFull c*l.prod^2 := by
  have t:=(first_basic hc).build ord (first_co hc co) (by rwa [one_mul])
  simp only [one_mul] at t
  have big:=hc.trans_le (Nat.le_mul_of_pos_right _ ord.pos)
  have pos:=Nat.mul_pos (first_pos c) (Nat.pow_pos ord.pos (n:=2))
  exact le_antisymm ((first_least big).2 ⟨pos,t ▸ (tau_isGreatest big pos).1⟩)
    (first_square hc ord co)

theorem early_pair (hc:1<c) (hq:q.Prime) (hp:p.Prime) (qbig:43≤q) (start:2*c≤q)
    (high:2*(c*q)≤p) :
    firstFull (c*q*p)=firstFull c*(q*p)^2 := by
  have lt:q<p:=by nlinarith
  have cp:c.Coprime p:=(hp.coprime_iff_not_dvd.mpr (fun x=>by
    have := Nat.le_of_dvd (by omega:0<c) x;omega)).symm
  have cq:c.Coprime q:=(hq.coprime_iff_not_dvd.mpr (fun x=>by
    have := Nat.le_of_dvd (by omega:0<c) x;omega)).symm
  have ord:Ordered [p,q]:=by simp [Ordered,hp,hq,lt,qbig,show 43≤p by omega]
  have z:=cheaper hc ord (by simpa using cp.mul_right cq) (by simp [Spaced,start,high])
  rw [List.prod_cons,List.prod_cons,List.prod_nil,mul_one,mul_comm p q,←mul_assoc] at z
  exact z

theorem late_pair (hc:1<c) (hq:q.Prime) (hp:p.Prime) (qbig:43≤q) (lt:q<p)
    (low:p<2*(c*q)) {k:ℕ} (size:65600*k^2≤p) (le:k<q) :
    k*(q*p)^2<firstFull (c*q*p) := by
  have ord:Ordered [p,q]:=by simp [Ordered,hp,hq,lt,qbig,show 43≤p by omega]
  obtain ⟨d,g,w⟩:=late (by omega:0<c) ord (first_pos _) (full_first
    (hc.trans_le (Nat.le_mul_of_pos_right _ ord.pos))) (by simpa using low)
  simp only [List.mem_singleton,exists_eq_left] at w
  have hi:k<d:=by rcases w with w|w <;> nlinarith
  rw [List.prod_cons,List.prod_cons,List.prod_nil,mul_one,mul_comm p q,←mul_assoc] at g
  rw [g]
  exact Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (Nat.mul_pos hq.pos hp.pos))

#print axioms early_pair
#print axioms late_pair
end
end Torus.Chord

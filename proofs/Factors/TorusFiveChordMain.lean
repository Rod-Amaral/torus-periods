import TorusFiveChordChain
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

theorem Base.test (h:Base a b c d) (ord:Ordered l) (cp:(c*d).Coprime l.prod)
    (size:∀p∈l,65600*d^2≤p) :
    tau (a*c*l.prod) (b*d*l.prod^2)=2*(a*c*l.prod) ↔ Spaced (a*c) l := by
  refine ⟨?_,h.build ord cp⟩
  induction l with
  | nil=>simp [Spaced]
  | cons p l ih=>
    have s:=h.frame ord cp (size p List.mem_cons_self)
    rw [Ordered] at ord
    let _:Fact p.Prime:=⟨ord.1⟩
    rw [List.prod_cons,Nat.coprime_mul_iff_right] at cp
    rw [width_cons,height_cons,Spaced,mul_right_comm a c,mul_right_comm b d,s.maximum]
    rw [mul_right_comm a l.prod,mul_right_comm b (l.prod^2)]
    exact fun e=>⟨ih ord.2.2.2 cp.2 (fun t u=>size t (List.mem_cons_of_mem p u)) e.1,e.2⟩

theorem Base.outer (h:Base a b c d) (ord:Ordered (p::l)) (cp:(c*d).Coprime (p::l).prod)
    (size:65600*d^2≤p) (sp:Spaced (a*c) l) :
    (exactFormula (a*c*(p::l).prod)).factorization p=2 ↔ 2*(a*c*l.prod)≤p := by
  have s:=h.frame ord cp size
  rw [Ordered] at ord
  let _:Fact p.Prime:=⟨ord.1⟩
  rw [List.prod_cons,Nat.coprime_mul_iff_right] at cp
  have peak:=h.build ord.2.2.2 cp.2 sp
  rw [width_cons,mul_right_comm a c]
  rw [mul_right_comm a c,mul_right_comm b d] at peak
  exact s.transition peak

theorem Base.digit (h:Base a b c d) (ord:Ordered (p::l)) (cp:(c*d).Coprime (p::l).prod)
    (size:65600*d^2≤p) (sp:Spaced (a*c) l)
    (room:l≠[] ∨ 2*(a*c)≤p^2) :
    (exactFormula (a*c*(p::l).prod)).factorization p=if 2*(a*c*l.prod)≤p then 2 else 3 := by
  have s:=h.frame ord cp size
  rw [Ordered] at ord
  let _:Fact p.Prime:=⟨ord.1⟩
  rw [List.prod_cons,Nat.coprime_mul_iff_right] at cp
  have peak:=h.build ord.2.2.2 cp.2 sp
  rw [width_cons,mul_right_comm a c]
  rw [mul_right_comm a c,mul_right_comm b d] at peak
  have t:=Stack.room sp ord.2.2.1 room
  rw [mul_right_comm a c] at t
  exact s.exact peak t

#print axioms Base.test
#print axioms Base.digit
end
end Torus.Chord

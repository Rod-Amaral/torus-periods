import TorusFiveArborRectOne
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

theorem decompose (hp:p.Prime) (hq:q.Prime) {e:ℤ}
    (T:e+2<(p:ℤ)+q) (a b:ℕ):Solved (p^a) (q^b) e:=by
  induction a generalizing b with
  | zero=>
    rw [pow_zero]
    exact Solved.swap (fun _ H P _=>single_factor hq H P)
  | succ a ih=>
    induction b with
    | zero=>rw [pow_zero];exact fun _ H P _=>single_factor hp H P
    | succ b ih' =>
      have A:p≤p*p^a:=Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)
      have B:q≤q*q^b:=Nat.le_mul_of_pos_right _ (Nat.pow_pos hq.pos)
      rcases le_total (p*p^a) (q*q^b) with L|L
      · rw [pow_succ' q]
        exact ((ih'.swap).step hq hp (by omega) (by omega)).swap
      rw [pow_succ' p]
      exact (ih (b+1)).step hp hq (by omega) (by omega)

theorem repair (hp:p.Prime) (hq:q.Prime) {F:Play (p^a)→Play (q^b)→ℤ}
    (H:Span (p^a) (q^b) F) (P:Positive F) (K:mass F+2<(p:ℤ)+q):
    ∃(ι:Type) (V:Finset ι) (f g:ι→Point),mass F=V.card ∧
      ∀u v,F u v=∑i∈V,hit u (f i)*hit v (g i):=
  (decompose hp hq K a b _ H P le_rfl).list (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)

theorem count_atoms (hm:0<m) (hn:0<n) (f g:ι→Point) (V:Finset ι):
    mass (fun u:Play m=>fun v:Play n=>∑i∈V,hit u (f i)*hit v (g i))=V.card:=by
  induction V using Finset.induction_on with
  | empty=>simp [mass,row]
  | @insert i V I ih=>
    simp only [sum_insert I,card_insert_of_notMem I,Nat.cast_add,Nat.cast_one]
    rw [mass_add,ih,add_comm]
    exact congrArg (fun x=>(V.card:ℤ)+x) (mass_unit hm hn (f i) (g i))

theorem mass_const (m n k:ℕ):
    mass (fun _:Play m=>fun _:Play n=>(k:ℤ))=↑(m*n*k:ℕ):=by
  simp [mass,row,mul_assoc]

end Rect

end Torus.Projection.Energy.Fill

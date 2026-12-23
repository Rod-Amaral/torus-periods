import TorusFiveArborLayersReal
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

open Crossing.Collapse

theorem protected_split (hp:p.Prime) (hq:q.Prime) (N:p≠q) (ha:2≤a) (hb:0<b)
    (hn:0<n) (D:d<edge p a) (E:q^b=2 ∨ d<edge q b)
    (M:d<allowance n d p a+allowance n d q b)
    (R:d<p^(a-excess n p a)) (H:Cap (p^a*q^b) n f) (J:2*(p^a*q^b)≤V.card+d):
    FullCount (p^a*q^b) 2 f V ∧ Pair (p^a*q^b) f V:=by
  by_cases L:excess n p a<a
  · have K:=two_powers hp hq N (by omega) hb hn (.inr D) E M
    exact actual hp hq N ha hb hn D H J (K _ _ H V J) L R
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt L),pow_zero] at R
  have B:=powers hp hq N (by omega:0<a) hb (.inr D) E
    (by have:=hp.two_le;have:=hq.two_le;omega)
  exact ⟨B.1 _ _ n hn H V J,B.2 _ _ n hn H V J⟩

theorem room (hp:p.Prime) (hk:2≤k) (U:k≤a-excess n p a):
    edge p k≤allowance n d p a:=by
  have K:2^2≤p^a:=(Nat.pow_le_pow_left hp.two_le 2).trans
    (Nat.pow_le_pow_right hp.pos (by omega))
  unfold allowance Crossing.Collapse.price
  rw [ite_eq_right (by omega:p^a≠2)]
  exact le_max_of_le_right (monotonic hp U)

theorem clean_powers (hp:p.Prime) (hq:q.Prime) (N:p≠q)
    (hn:0<n) (D:d<edge p a) (E:d<edge q b)
    (hk:2≤k) (hl:2≤l)
    (U:k≤a-excess n p a) (W:l≤b-excess n q b)
    (M:d<edge p k+edge q l) (H:Cap (p^a*q^b) n f) (J:2*(p^a*q^b)≤V.card+d):
    FullCount (p^a*q^b) 2 f V ∧ Pair (p^a*q^b) f V:=by
  have A:=M.trans_le (Nat.add_le_add (room (d:=d) hp hk U) (room (d:=d) hq hl W))
  rcases le_total (edge q l) (edge p k) with O|O
  · have B:=(small_edge hp hk).trans (Nat.pow_le_pow_right hp.pos U)
    exact protected_split hp hq N (by omega) (by omega) hn D (.inr E) A (by omega) H J
  rw [mul_comm (p^a)] at H J ⊢
  have B:=(small_edge hq hl).trans (Nat.pow_le_pow_right hq.pos W)
  rw [add_comm] at A
  exact protected_split hq hp N.symm (by omega) (by omega) hn E (.inr D) A (by omega) H J

end Layers


end Rect

end Torus.Projection.Energy.Fill

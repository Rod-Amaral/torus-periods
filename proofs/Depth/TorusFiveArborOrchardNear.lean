import TorusFiveArborOrchardThin
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

def away (p a:ℕ) (f:ℕ→ZMod p) (A:ZMod p):ℕ:=
  ((range (p^a)).filter (fun x=>f x≠A)).card

omit [Fact p.Prime] in
theorem away_sum (p a:ℕ) (f:ℕ→ZMod p) (A:ZMod p):
    groupSize p a f A+away p a f A=p^a:=by
  exact (card_filter_add_card_filter_not (s:=range (p^a)) (fun x=>f x=A)).trans (card_range _)

omit [Fact p.Prime] in
theorem away_near:Near p a f A ↔ 2*p*away p a f A≤p^a:=by
  have E:=congrArg (fun u:ℕ=>2*p*u) (away_sum p a f A)
  change 2*p*(_+_)=_ at E
  rw [mul_add] at E
  unfold Near
  omega

theorem away_step (a:ℕ) (f:ℕ→ZMod p) (A:ZMod p):
    away p (a+1) f A=∑i:F,away p a (f ∘ put i) A:=by
  unfold away
  simp only [card_filter]
  rw [sum_digits];rfl

theorem every_major (O:2<p) (V:Near p (a+1) f A) (i:F):
    Majority p a (f ∘ put i) A:=by
  have E:=away_near.mp V
  rw [away_step,pow_succ',mul_comm 2 p,mul_assoc] at E
  have Q:=Nat.le_of_mul_le_mul_left E (prime p).pos
  have K:=single_le_sum (f:=fun i=>away p a (f ∘ put i) A)
    (fun _ _=>Nat.zero_le _) (mem_univ i)
  have L:=away_sum p a (f ∘ put i) A
  obtain ⟨b,B₁⟩:=((prime p).odd_of_ne_two (by omega)).pow (n:=a)
  unfold Majority
  omega

theorem one_near (V:Near p (a+1) f A):∃i:F,Near p a (f ∘ put i) A:=by
  simp_rw [away_near] at V ⊢
  by_contra! L
  have R:=sum_lt_sum_of_nonempty (s:=univ) (f:=fun _:F=>p^a)
    (g:=fun i=>2*p*away p a (f ∘ put i) A) univ_nonempty (fun i _=>L i)
  rw [←mul_sum,←away_step,sum_const,card_univ,ZMod.card,smul_eq_mul,←pow_succ'] at R
  exact R.not_ge V

theorem near_canopy (O:2<p) (V:Near p (a+1) f A):Canopy p A (a+1) f:=by
  induction a generalizing f with
  | zero=>
    apply Canopy.base
    intro x X
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    obtain ⟨v,V',E⟩:=(every_major O V i).present
    rw [pow_zero] at U V'
    rw [show u=v by omega]
    exact E
  | succ a ih=>
    obtain ⟨i,T⟩:=one_near V
    exact Canopy.step (every_major O V) i (ih T)
end Torus.Pencil.Arbor.Depth

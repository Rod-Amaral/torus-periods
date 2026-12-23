import TorusFiveStripConcentrate
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

def Family (f : I→Point) (V : Finset I) (u : Q) (z : P) :=
    ∀ i∈V, low q (f i)=u ∧ low p (f i)=z
def ordinate (t : P) (a : Point) := high p a - t*col p a

noncomputable def stripe (f : I→Point) (V : Finset I) (L : P × P) :=
    V.filter (fun i => ordinate L.1 (f i)=L.2)

noncomputable def sparse (p : ℕ) [Fact p.Prime] (f : I→Point) (V : Finset I) :=
    univ.filter (fun L : ZMod p × ZMod p => (stripe f V L).card≤2)

omit [Fintype I] in
theorem aligned {L : P × P} {i j k} (a : i∈stripe f V L) (b : j∈stripe f V L)
    (c : k∈stripe f V L) :
    det (cell p (f i)) (cell p (f j)) (cell p (f k))=0 := by
  have e := (mem_filter.mp a).2
  have g := (mem_filter.mp b).2
  have h := (mem_filter.mp c).2
  unfold ordinate at e g h
  simp only [det,cell]
  linear_combination (col p (f j)-col p (f i))*(h-e) - (col p (f k)-col p (f i))*(g-e)

theorem Family.at_most (a : Family f V u z) (h : Grid q p f) (L : P × P) :
    (stripe f V L).card≤q+1 := by
  have sub (i : stripe f V L) := a _ (mem_filter.mp i.property).1
  have count := h.swap.limit (fun i : stripe f V L => i.val) Subtype.val_injective
    (u:=z) (z:=u) (fun i => (sub i).2) (fun i => (sub i).1)
    (fun i j k => aligned i.property j.property k.property)
  rwa [Fintype.card_coe] at count

omit [Fintype I] in
theorem stripe_sum (p : ℕ) [Fact p.Prime] (V : Finset I) (f : I→Point) :
    ∑ L : ZMod p × ZMod p, (stripe f V L).card = p*V.card := by
  have per (t : ZMod p) : ∑ c : ZMod p, (stripe f V (t,c)).card=V.card := by
    simp only [stripe]
    rw [sum_card_fiberwise_eq_card_filter V univ (fun i => ordinate t (f i))]
    simp
  rw [Fintype.sum_prod_type]
  simp [per,ZMod.card]

theorem Family.budget (a : Family f V u z) (h : Grid q p f) :
    (sparse p f V).card*(q-1)+p*V.card ≤ p*p*(q+1) := by
  have le : ∑ L : P × P, ((if (stripe f V L).card≤2 then 1 else 0)*(q-1)
      + (stripe f V L).card) ≤ ∑ _L : P × P, (q+1) := by
    apply sum_le_sum
    intro L _
    have := a.at_most h L
    have := h.left
    split <;> simp only [one_mul,zero_mul] <;> omega
  rw [sum_add_distrib,←sum_mul,sum_boole,Nat.cast_id,stripe_sum,sum_const,card_univ,
    Fintype.card_prod,ZMod.card,smul_eq_mul] at le
  exact le

#print axioms Family.budget
end Torus.Strips

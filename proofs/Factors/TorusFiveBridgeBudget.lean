import TorusFiveBridgePlane
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V : Finset I} {u:ZMod q}

def offset (t:Option P) (x:Point) : P :=
  match t with
  | none => col p x
  | some a => low p x - a*col p x

noncomputable def ray (f : I→Point) (V : Finset I) (L : Option P × P) :=
    V.filter (fun i => offset L.1 (f i)=L.2)

noncomputable def poor (p : ℕ) [Fact p.Prime] (f : I→Point) (V : Finset I) :=
    univ.filter (fun L : Option (ZMod p) × ZMod p => (ray f V L).card≤2)

omit [Fintype I] in
theorem aligned {L : Option P × P} {i j k} (a : i∈ray f V L) (b : j∈ray f V L)
    (c : k∈ray f V L) :
    det (xy p (f i)) (xy p (f j)) (xy p (f k))=0 := by
  have e := (mem_filter.mp a).2
  have g := (mem_filter.mp b).2
  have h := (mem_filter.mp c).2
  rcases L with ⟨_|t,d⟩
  · have x : col p (f j)=col p (f i) := g.trans e.symm
    have y : col p (f k)=col p (f i) := h.trans e.symm
    simp only [col] at x y
    simp [det,xy,x,y]
  simp only [offset,low,col] at e g h
  simp only [det,xy]
  linear_combination ((f j).1-(f i).1 : P)*(h-e) - ((f k).1-(f i).1 : P)*(g-e)

theorem Board.at_most (h : Board q p f) (a : ∀ i∈V, low q (f i)=u) (L : Option P × P) :
    (ray f V L).card≤q+1 := by
  have sub (i : ray f V L) := a _ (mem_filter.mp i.property).1
  have count := h.limit (fun i : ray f V L => i.val) Subtype.val_injective
    sub (fun i j k => aligned i.property j.property k.property)
  rwa [Fintype.card_coe] at count

omit [Fintype I] in
theorem ray_sum (p : ℕ) [Fact p.Prime] (V : Finset I) (f : I→Point) :
    ∑ L : Option (ZMod p) × ZMod p, (ray f V L).card = (p+1)*V.card := by
  have per (t : Option (ZMod p)) : ∑ c : ZMod p, (ray f V (t,c)).card=V.card := by
    simp only [ray]
    rw [sum_card_fiberwise_eq_card_filter V univ (fun i => offset t (f i))]
    simp
  rw [Fintype.sum_prod_type]
  simp [per,ZMod.card]

theorem Board.budget (h : Board q p f) (a : ∀ i∈V, low q (f i)=u) :
    (poor p f V).card*(q-1)+(p+1)*V.card ≤ (p+1)*p*(q+1) := by
  have le : ∑ L : Option P × P, ((if (ray f V L).card≤2 then 1 else 0)*(q-1)
      + (ray f V L).card) ≤ ∑ _L : Option P × P, (q+1) := by
    apply sum_le_sum
    intro L _
    have := h.at_most a L
    have := h.odd
    split <;> simp only [one_mul,zero_mul] <;> omega
  rw [sum_add_distrib,←sum_mul,sum_boole,Nat.cast_id,ray_sum,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_option,ZMod.card,smul_eq_mul] at le
  exact le

#print axioms Board.budget
end Torus.Bridge

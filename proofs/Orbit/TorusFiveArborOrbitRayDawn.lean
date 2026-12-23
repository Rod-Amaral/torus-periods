import TorusFiveArborOrbitRayFlareMany
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


variable {α β:Type}

theorem cauchy (A:Finset α) (f:α→ℕ):
    (∑x∈A,f x)^2≤A.card*(∑x∈A,f x^2):=by
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq A (fun _=>1) f

theorem upper (A:Finset α) (f:α→ℕ) (H:∀x∈A,K*f x≤m):
    K*(∑x∈A,f x)≤A.card*m:=by
  rw [mul_sum,←smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ H

theorem lower (A:Finset α) (f:α→ℕ) (H:∀x∈A,m≤K*f x):
    A.card*m≤K*(∑x∈A,f x):=by
  rw [mul_sum,←smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ H

theorem exchange (A:Finset α) (B:Finset β) (P:α→β→Prop):
    ∑x∈A,(B.filter (P x)).card=∑y∈B,(A.filter (fun x=>P x y)).card:=by
  simp only [card_filter]
  exact sum_comm

def reps (X:Finset G) (g:G):Finset (G×G):=
  (X×ˢX).filter (fun t=>t.1/t.2=g)

def count (X:Finset G) (g:G):ℕ:=(reps X g).card

def energy (X:Finset G):ℕ:=∑g,count X g^2

def popular (X:Finset G) (K m:ℕ):Finset G:=univ.filter (fun g=>m≤K*count X g)

omit [Fintype G] in
theorem rep : (x,y)∈reps X g ↔ x∈X ∧ y∈X ∧ x/y=g:=by
  simp [reps,and_assoc]

omit [Fintype G] in
theorem count_le (X:Finset G) (g:G):count X g≤X.card:=by
  apply card_le_card_of_injOn Prod.fst
  · intro p I
    exact (mem_product.mp (mem_filter.mp I).1).1
  intro p I q J E
  have H:=((mem_filter.mp I).2.trans (mem_filter.mp J).2.symm)
  exact Prod.ext E (by rw [E] at H; simpa using H)

theorem mass (X:Finset G):∑g,count X g=X.card^2:=by
  have C:=sum_card_fiberwise_eq_card_filter (X×ˢX) univ (fun t=>t.1/t.2)
  simpa [count,reps,card_product,sq] using C

theorem pop : g∈popular X K m↔m≤K*count X g:=by simp [popular]

omit [Fintype G] in
theorem total (X T:Finset G):
    ∑g∈T,count X g=((X×ˢX).filter (fun t=>t.1/t.2∈T)).card:=
  sum_card_fiberwise_eq_card_filter (X×ˢX) T (fun t:G×G=>t.1/t.2)

end
end Torus.Duplex.Ridge.Dawn
